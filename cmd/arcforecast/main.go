// Command arcforecast tests one global Chebyshev arc at T=8,p=32.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"runtime/debug"
	"time"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

const maxBytes = 512 << 10

func prepare(l blockrecord.Launch) (*launch, error) {
	q := new(launch)
	grid := func(dst *big.Int, r *big.Rat) bool {
		var rem big.Int
		dst.Mul(r.Num(), unit).DivMod(dst, r.Denom(), &rem)
		return rem.Sign() == 0 && dst.CmpAbs(power(bits+3)) <= 0
	}
	var total big.Int
	for i, m := range l.Mass {
		if !grid(&q.m[i], m) || m.Sign() <= 0 {
			return nil, fmt.Errorf("unsupported mass %d", i)
		}
		total.Add(&total, &q.m[i])
	}
	if total.Cmp(new(big.Int).Lsh(big.NewInt(3), bits-2)) > 0 {
		return nil, fmt.Errorf("total mass exceeds 3/4")
	}
	for i := range l.X {
		if !grid(&q.state[i], l.X[i]) || !grid(&q.state[i+9], l.V[i]) {
			return nil, fmt.Errorf("unsupported launch component %d", i)
		}
	}
	return q, nil
}

func readout(l blockrecord.Launch, c arc) string {
	f := blockrecord.Forecast{Launch: l, Time: big.NewRat(8, 1), P: 32}
	for i := range f.Answer {
		z := c[i].endpoint(false)
		f.Answer[i] = new(big.Rat).SetFrac(z.Rsh(z, bits-36), power(36))
	}
	return f.ArcString()
}

// Fixed dimensions and one signed decimal integer per coefficient.
func encode(record string, c arc) ([]byte, error) {
	var b bytes.Buffer
	fmt.Fprintln(&b, record)
	for _, p := range c {
		for i := range p {
			if p[i].BitLen() > bits+8 {
				return nil, fmt.Errorf("coefficient cap")
			}
			fmt.Fprintln(&b, &p[i])
		}
	}
	return b.Bytes(), nil
}

func decode(r io.Reader, record string) (arc, error) {
	var c arc
	data, err := io.ReadAll(io.LimitReader(r, maxBytes+1))
	if err != nil {
		return c, err
	}
	if len(data) > maxBytes {
		return c, fmt.Errorf("artifact size cap")
	}
	header, data, ok := bytes.Cut(data, []byte{'\n'})
	if !ok || string(header) != record {
		return c, fmt.Errorf("forecast mismatch")
	}
	for k := range c {
		c[k] = make(line, degree+1)
		for j := range c[k] {
			var raw []byte
			raw, data, ok = bytes.Cut(data, []byte{'\n'})
			if !ok || len(raw) > 72 {
				return c, fmt.Errorf("malformed coefficient")
			}
			z, ok := c[k][j].SetString(string(raw), 10)
			if !ok || z.BitLen() > bits+8 || z.String() != string(raw) {
				return c, fmt.Errorf("invalid coefficient %d:%d", k, j)
			}
		}
	}
	if len(data) != 0 {
		return c, fmt.Errorf("trailing data")
	}
	return c, nil
}

func run(launchText, path, record string, replay bool) error {
	l, err := blockrecord.ParseLaunch(launchText)
	if err != nil {
		return err
	}
	q, err := prepare(l)
	if err != nil {
		return err
	}
	start := time.Now()
	var c arc
	if replay {
		if _, err := blockrecord.ParseArc(launchText, record); err != nil {
			return err
		}
		f, err := os.Open(path)
		if err != nil {
			return err
		}
		defer f.Close()
		c, err = decode(f, record)
		if err != nil {
			return err
		}
	} else {
		c = propose(q)
		fmt.Fprintln(os.Stderr, "proposal:", time.Since(start))
	}
	worst, err := check(q, c)
	if err != nil {
		return err
	}
	text := readout(l, c)
	if replay {
		if text != record {
			return fmt.Errorf("endpoint mismatch")
		}
		fmt.Printf("Go residual check passed: < 2^%d, %s\n", worst, time.Since(start))
		return nil
	}
	data, err := encode(text, c)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	if closeErr := f.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		os.Remove(path)
		return err
	}
	fmt.Fprintf(os.Stderr, "T=8 p=32; Go residuals < 2^%d; %d bytes; total %s\n", worst, len(data), time.Since(start))
	_, err = fmt.Println(text)
	return err
}

func main() {
	debug.SetMemoryLimit(512 << 20)
	l := flag.String("launch", "", "TB1L launch")
	path := flag.String("cert", "", "Cheb.1 artifact path (new for production)")
	record := flag.String("check", "", "check this forecast against the saved artifact instead of proposing")
	flag.Parse()
	if flag.NArg() != 0 || *l == "" || *path == "" {
		flag.Usage()
		os.Exit(2)
	}
	replay := false
	flag.Visit(func(f *flag.Flag) {
		if f.Name == "check" {
			replay = true
		}
	})
	timer := time.AfterFunc(120*time.Second, func() { fmt.Fprintln(os.Stderr, "inconclusive: deadline"); os.Exit(1) })
	defer timer.Stop()
	if err := run(*l, *path, *record, replay); err != nil {
		fmt.Fprintln(os.Stderr, "inconclusive:", err)
		os.Exit(1)
	}
}
