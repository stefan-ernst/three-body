// Command lastvisit predicts and independently replays a last diameter visit.
package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"math/big"
	"os"
	"os/exec"
	"runtime/debug"
	"time"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
	"github.com/stefan-ernst/three-body/internal/exact"
	"github.com/stefan-ernst/three-body/internal/oneblock"
)

func selectDates(l blockrecord.Launch, r *big.Rat, rows [8][18]*big.Rat, log io.Writer) (blockrecord.Window, error) {
	w := blockrecord.Window{Launch: l, Radius: r}
	r2 := fixed(r).pow(2)
	errorRadius := big.NewRat(1, 1<<32)
	cut := fixed(add(l.Mass[1], l.Mass[2])).pow(2).times(r2)
	for i, row := range rows {
		t := big.NewRat(int64(i+1), 8)
		p := enclose(row[:9], errorRadius)
		inner := p.inside(r2)
		beyond := r2.below(square(p[0].minus(p[2])))
		near := square(p.observer(l.Mass)).below(cut)
		fmt.Fprintf(log, "T=%s inside=%t pair02>R=%t rho<R=%t\n", t.RatString(), inner, beyond, near)
		if i == 7 {
			if err := outside(l.Mass, p, enclose(row[9:], errorRadius), r2); err != nil {
				return w, err
			}
		} else if w.Early == nil && beyond && near {
			w.Early = t
		} else if w.Early != nil && i >= 3 && inner {
			w.Lower = t
		}
	}
	if w.Lower == nil {
		return w, fmt.Errorf("no certified excursion followed by a return in [1/2,1)")
	}
	return w, nil
}

func predict(ctx context.Context, launch, radius, path string, out, log io.Writer) error {
	l, err := blockrecord.ParseLaunch(launch)
	if err != nil {
		return err
	}
	if len(radius) > 160 {
		return blockrecord.ErrLimit
	}
	r, err := exact.Fraction(radius)
	if err != nil || r.Sign() <= 0 || r.RatString() != radius {
		return fmt.Errorf("expected positive canonical radius")
	}
	if !enclose(l.X[:], new(big.Rat)).inside(fixed(r).pow(2)) {
		return fmt.Errorf("launch not strictly inside")
	}
	var x [18]*big.Rat
	copy(x[:9], l.X[:])
	copy(x[9:], l.V[:])
	rows, payload, err := oneblock.Eighths(ctx, l.Mass, x, 32)
	if err != nil {
		return err
	}
	w, err := selectDates(l, r, rows, log)
	if err != nil {
		return err
	}
	s, cert, err := blockrecord.Pack(launch, "1", "32", oneblock.Header().String(), payload)
	if err != nil {
		return err
	}
	upper := blockrecord.Forecast{Launch: l, Time: big.NewRat(1, 1), P: 32, Answer: rows[7]}
	if s != upper.String() {
		return fmt.Errorf("upper answer mismatch")
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	file, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return err
	}
	_, err = file.Write(append([]byte(w.String()+"\n"), cert...))
	if closeErr := file.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		os.Remove(path)
		return err
	}
	fmt.Fprintf(log, "Temporary excursion at %s; last visit in [%s,1); body 0 escapes, binary 1–2. Run replay to verify.\n", w.Early.RatString(), w.Lower.RatString())
	_, err = fmt.Fprintln(out, w.String())
	return err
}

func replay(ctx context.Context, launch, radius, window, path string, out io.Writer) error {
	if _, err := blockrecord.ParseWindow(launch, radius, window); err != nil {
		return err
	}
	f, err := os.Open(path)
	if err != nil {
		return err
	}
	defer f.Close()
	data, err := io.ReadAll(io.LimitReader(f, blockrecord.MaxBytes+1))
	if err != nil {
		return err
	}
	if len(data) > blockrecord.MaxBytes {
		return blockrecord.ErrLimit
	}
	bound, cert, ok := bytes.Cut(data, []byte("\n"))
	if !ok || string(bound) != window {
		return fmt.Errorf("window binding mismatch")
	}
	_, rest, ok := bytes.Cut(cert, []byte("\n"))
	state, _, found := bytes.Cut(rest, []byte("\n"))
	if !ok || !found || len(state) > 8192 {
		return fmt.Errorf("missing state record")
	}
	h, raw, err := blockrecord.Unpack(launch, string(state), bytes.NewReader(cert))
	if err != nil {
		return err
	}
	cmd := exec.CommandContext(ctx, "foundation/.lake/build/bin/checkEscape", launch, radius, window, string(state), h)
	cmd.Stdin = bytes.NewReader(raw)
	res, err := cmd.CombinedOutput()
	if ctx.Err() != nil {
		return ctx.Err()
	}
	if err != nil || string(res) != "accepted\n" {
		return fmt.Errorf("Lean replay failed (%v): %s", err, res)
	}
	_, err = out.Write(res)
	return err
}

func run(args []string, out, log io.Writer) error {
	if len(args) == 4 && args[0] == "predict" {
		ctx, cancel := context.WithTimeout(context.Background(), 120*time.Second)
		defer cancel()
		return predict(ctx, args[1], args[2], args[3], out, log)
	}
	if len(args) == 5 && args[0] == "replay" {
		ctx, cancel := context.WithTimeout(context.Background(), 300*time.Second)
		defer cancel()
		return replay(ctx, args[1], args[2], args[3], args[4], out)
	}
	return fmt.Errorf("usage: lastvisit predict LAUNCH R CERT | lastvisit replay LAUNCH R WINDOW CERT")
}

func main() {
	debug.SetMemoryLimit(512 << 20)
	if err := run(os.Args[1:], os.Stdout, os.Stderr); err != nil {
		fmt.Fprintln(os.Stderr, "inconclusive:", err)
		os.Exit(1)
	}
}
