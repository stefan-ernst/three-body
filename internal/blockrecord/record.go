// Package blockrecord binds copyable rational state predictions to independent
// one-block replay data. Parsing a record does not certify a prediction.
package blockrecord

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"math/big"
	"strconv"
	"strings"

	"github.com/stefan-ernst/three-body/internal/exact"
)

const MaxBytes = 32 << 20

var ErrLimit = errors.New("record limit exceeded")

type Launch struct {
	Mass [3]*big.Rat
	X, V [9]*big.Rat
}

type Forecast struct {
	Launch Launch
	Time   *big.Rat
	P      int
	Answer [18]*big.Rat
}

// Header describes the dense powers of the three arrays. Y and A are
// counts, K is a total degree. A=0 encodes empty lines.
type Header struct {
	Depth, Y, A, K, Bits int
	R, Delta, M, Eps, B  *big.Rat
}

func appendRats(s string, values ...*big.Rat) string {
	var b strings.Builder
	b.WriteString(s)
	for _, x := range values {
		b.WriteByte(' ')
		b.WriteString(x.RatString())
	}
	return b.String()
}

func (l Launch) String() string {
	s := appendRats("TB1L G1 0", l.Mass[:]...)
	return appendRats(appendRats(s, l.X[:]...), l.V[:]...)
}

func (f Forecast) String() string {
	return f.text("R16.1")
}

// ArcString uses a separate formula tag. This is not a BlockCheck input.
func (f Forecast) ArcString() string { return f.text("Cheb.1") }

// KickString identifies the compensated vertical-kick formula.
func (f Forecast) KickString() string { return f.text("Kick.1") }

// SplitString uses independent radial and axial launch actions.
func (f Forecast) SplitString() string { return f.text("Split.1") }

// TideString identifies a direct departing-binary formula, not a block proof.
func (f Forecast) TideString() string { return f.text("Tide.1") }

// ReturnString uses two physical clocks for a bound hierarchical triple.
func (f Forecast) ReturnString() string { return f.text("Return.1") }

func (f Forecast) text(formula string) string {
	s := fmt.Sprintf("TB1S %s %s %d", formula, f.Time.RatString(), f.P)
	return appendRats(s, f.Answer[:]...) + " " + f.Launch.String()
}

func (h Header) String() string {
	s := fmt.Sprintf("TB1C R16.1 %d %d %d %d %d", h.Depth, h.Y, h.A, h.K, h.Bits)
	return appendRats(s, h.R, h.Delta, h.M, h.Eps, h.B)
}

func fraction(s string) (*big.Rat, error) {
	if len(s) > 160 {
		return nil, ErrLimit
	}
	q, err := exact.Fraction(s)
	if err != nil || q.RatString() != s {
		return nil, errors.New("noncanonical rational")
	}
	return q, nil
}

func natural(s string, max int) (int, error) {
	n, err := strconv.Atoi(s)
	if err != nil || n < 0 || strconv.Itoa(n) != s {
		return 0, errors.New("noncanonical natural")
	}
	if n > max {
		return 0, ErrLimit
	}
	return n, nil
}

func fill(dst []*big.Rat, fields []string) error {
	for i := range dst {
		q, err := fraction(fields[i])
		if err != nil {
			return err
		}
		dst[i] = q
	}
	return nil
}

func ParseLaunch(s string) (Launch, error) {
	var l Launch
	if len(s) > 4096 {
		return l, ErrLimit
	}
	v := strings.Split(s, " ")
	if len(v) != 24 || v[0] != "TB1L" || v[1] != "G1" || v[2] != "0" {
		return l, errors.New("invalid launch")
	}
	if err := fill(l.Mass[:], v[3:]); err != nil {
		return l, err
	}
	if err := fill(l.X[:], v[6:]); err != nil {
		return l, err
	}
	if err := fill(l.V[:], v[15:]); err != nil {
		return l, err
	}
	for i, m := range l.Mass {
		if m.Sign() <= 0 {
			return l, errors.New("nonpositive mass")
		}
		for j := 0; j < i; j++ {
			if v[6+3*i] == v[6+3*j] && v[7+3*i] == v[7+3*j] && v[8+3*i] == v[8+3*j] {
				return l, errors.New("coincident positions")
			}
		}
	}
	return l, nil
}

func ParseForecast(launch, s string) (Forecast, error) {
	return parse(launch, s, "R16.1")
}

func ParseArc(launch, s string) (Forecast, error) {
	f, err := parse(launch, s, "Cheb.1")
	if err == nil && (f.Time.Cmp(big.NewRat(8, 1)) != 0 || f.P != 32) {
		return Forecast{}, errors.New("Cheb.1 requires T=8 and p=32")
	}
	return f, err
}

func parse(launch, s, formula string) (Forecast, error) {
	var f Forecast
	if len(s) > 8192 {
		return f, ErrLimit
	}
	v := strings.SplitN(s, " ", 23)
	if len(v) != 23 || v[0] != "TB1S" || v[1] != formula {
		return f, errors.New("unsupported forecast")
	}
	if v[22] != launch {
		return f, errors.New("launch binding mismatch")
	}
	var err error
	if f.Launch, err = ParseLaunch(launch); err != nil {
		return f, err
	}
	if f.Time, err = fraction(v[2]); err != nil {
		return f, err
	}
	if f.P, err = natural(v[3], 256); err != nil {
		return f, err
	}
	if err := fill(f.Answer[:], v[4:]); err != nil {
		return f, err
	}
	return f, nil
}

func ParseHeader(s string) (Header, error) {
	var h Header
	if len(s) > 1024 {
		return h, ErrLimit
	}
	v := strings.Split(s, " ")
	if len(v) != 12 || v[0] != "TB1C" || v[1] != "R16.1" {
		return h, errors.New("unsupported certificate")
	}
	for i, dst := range []*int{&h.Depth, &h.Y, &h.A, &h.K, &h.Bits} {
		n, err := natural(v[2+i], [...]int{256, 97, 49, 36, 126}[i])
		if err != nil {
			return h, err
		}
		*dst = n
	}
	if h.Y == 0 {
		return h, errors.New("empty state")
	}
	for i, dst := range []**big.Rat{&h.R, &h.Delta, &h.M, &h.Eps, &h.B} {
		q, err := fraction(v[7+i])
		if err != nil {
			return h, err
		}
		*dst = q
	}
	return h, nil
}

func (h Header) PayloadBytes() int {
	return 16 * (21*h.Y + 441*h.A + 441*(h.K+1)*(h.K+2)/2 + 18)
}

// Pack takes the answer from the payload, never from a cached forecast.
func Pack(launch, date, precision, settings string, raw []byte) (string, []byte, error) {
	h, err := ParseHeader(settings)
	if err != nil {
		return "", nil, err
	}
	if len(raw) != h.PayloadBytes() {
		return "", nil, errors.New("wrong payload size")
	}
	answer := raw[len(raw)-18*16:]
	den := new(big.Int).Lsh(big.NewInt(1), uint(h.Bits))
	mod := new(big.Int).Lsh(big.NewInt(1), 128)
	var values [18]*big.Rat
	for i := range values {
		b := answer[16*i : 16*i+16]
		z := new(big.Int).SetBytes(b)
		if b[0]&128 != 0 {
			z.Sub(z, mod)
		}
		values[i] = new(big.Rat).SetFrac(z, den)
	}
	s := appendRats("TB1S R16.1 "+date+" "+precision, values[:]...) + " " + launch
	if _, err := ParseForecast(launch, s); err != nil {
		return "", nil, err
	}
	data := append([]byte(settings+"\n"+s+"\n"), raw...)
	sum := sha256.Sum256(data)
	return s, append(data, sum[:]...), nil
}

// Unpack checks framing and byte-for-byte bindings. Only Lean may report acceptance.
func Unpack(launch, forecast string, r io.Reader) (string, []byte, error) {
	if _, err := ParseForecast(launch, forecast); err != nil {
		return "", nil, err
	}
	data, err := io.ReadAll(io.LimitReader(r, MaxBytes+1))
	if err != nil {
		return "", nil, err
	}
	if len(data) > MaxBytes {
		return "", nil, ErrLimit
	}
	if len(data) < sha256.Size {
		return "", nil, errors.New("truncated certificate")
	}
	msg := data[:len(data)-sha256.Size]
	sum := sha256.Sum256(msg)
	if !bytes.Equal(sum[:], data[len(msg):]) {
		return "", nil, errors.New("certificate checksum")
	}
	head, tail, ok := bytes.Cut(msg, []byte{'\n'})
	if !ok || len(head) > 1024 {
		return "", nil, errors.New("invalid header")
	}
	h, err := ParseHeader(string(head))
	if err != nil {
		return "", nil, err
	}
	text, raw, ok := bytes.Cut(tail, []byte{'\n'})
	if !ok || !bytes.Equal(text, []byte(forecast)) {
		return "", nil, errors.New("forecast binding mismatch")
	}
	if len(raw) != h.PayloadBytes() {
		return "", nil, errors.New("wrong payload size")
	}
	return string(head), raw, nil
}
