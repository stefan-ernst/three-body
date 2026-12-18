// Command predict proposes a signed physical state from a pasted launch.
// stdout is one clipboard record; the certificate is a separate new file.
package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"runtime/debug"
	"strconv"
	"time"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
	"github.com/stefan-ernst/three-body/internal/exact"
	"github.com/stefan-ernst/three-body/internal/oneblock"
)

const (
	maxTime = 120 * time.Second
	maxSize = blockrecord.MaxBytes
)

func run(args []string, out, log io.Writer) error {
	start := time.Now()
	fs := flag.NewFlagSet("predict", flag.ContinueOnError)
	fs.SetOutput(log)
	launch := fs.String("launch", "", "pasted launch record")
	date := fs.String("time", "", "signed physical date, integer or n/d in [-1,1]")
	p := fs.Int("p", 32, "Euclidean error at most 2^-p (0 to 42)")
	path := fs.String("cert", "", "new file for the replay artifact")
	budget := fs.Duration("timeout", maxTime, "forecast deadline, at most 120s")
	size := fs.Int("max-bytes", maxSize, "certificate budget, at most 32 MiB")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 || *launch == "" || *path == "" || *date == "" || len(*date) > 80 {
		return fmt.Errorf("supply -launch, -time and -cert; see -help")
	}
	if *budget <= 0 || *budget > maxTime || *size < oneblock.PayloadSize || *size > maxSize {
		return fmt.Errorf("budget requires 0 < timeout <= %s and %d to %d certificate bytes", maxTime, oneblock.PayloadSize, maxSize)
	}
	ctx, cancel := context.WithDeadline(context.Background(), start.Add(*budget))
	defer cancel()
	t, err := exact.Fraction(*date)
	if err != nil {
		return err
	}
	l, err := blockrecord.ParseLaunch(*launch)
	if err != nil {
		return err
	}
	var x [18]*big.Rat
	copy(x[:9], l.X[:])
	copy(x[9:], l.V[:])
	answer, payload, err := oneblock.Forecast(ctx, l.Mass, x, t, *p)
	if err != nil {
		return err
	}
	record, artifact, err := blockrecord.Pack(*launch, t.RatString(), strconv.Itoa(*p), oneblock.Header().String(), payload)
	if err != nil {
		return err
	}
	expected := blockrecord.Forecast{Launch: l, Time: t, P: *p, Answer: answer}
	if record != expected.String() {
		return fmt.Errorf("packed answer differs from checked coordinates")
	}
	if len(artifact) > *size {
		return fmt.Errorf("need %d certificate bytes", len(artifact))
	}
	if err := save(ctx, *path, artifact); err != nil {
		return err
	}
	fmt.Fprintf(log, "T=%s p=%d; Go checks passed; %d certificate bytes; %s\n", t.RatString(), *p, len(artifact), time.Since(start))
	printState(log, answer)
	_, err = fmt.Fprintln(out, record)
	return err
}

func save(ctx context.Context, path string, data []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	closeErr := f.Close()
	if err == nil {
		err = closeErr
	}
	if err == nil {
		err = ctx.Err()
	}
	if err != nil {
		os.Remove(path)
	}
	return err
}

func printState(w io.Writer, y [18]*big.Rat) {
	for i := range 3 {
		fmt.Fprintf(w, "body %d", i)
		for j, name := range []string{"x", "v"} {
			b := 9*j + 3*i
			fmt.Fprintf(w, "  %s=(%s, %s, %s)", name, y[b].FloatString(15), y[b+1].FloatString(15), y[b+2].FloatString(15))
		}
		fmt.Fprintln(w)
	}
}

func main() {
	debug.SetMemoryLimit(512 << 20)
	if err := run(os.Args[1:], os.Stdout, os.Stderr); err != nil {
		if err == flag.ErrHelp {
			return
		}
		fmt.Fprintln(os.Stderr, "inconclusive:", err)
		os.Exit(1)
	}
}
