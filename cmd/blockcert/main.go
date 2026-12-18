// Command blockcert packages state proposals and runs an independent Lean checker.
package main

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

var inconclusive = errors.New("inconclusive")

const fixtureLaunch = "TB1L G1 0 1 1 1 0 0 0 3 0 0 0 4 0 0 0 0 0 0 1 0 1 0"
const fixtureHeader = "TB1C R16.1 40 1 0 0 32 1/2560 1/256000 21 0 65536"

// BlockStart.seed: a constant launch and identity kernel, only for testing I/O.
func fixture() []byte {
	grid := int64(1) << 32
	values := make([]int64, 21+441+18)
	values[3], values[7], values[14], values[16] = 3*grid, 4*grid, grid, grid
	values[18], values[19], values[20] = grid/3, grid/5, grid/4
	for i := range 21 {
		values[21+22*i] = grid
	}
	copy(values[21+441:], values[:18])
	raw := make([]byte, 16*len(values))
	for i, v := range values {
		big.NewInt(v).FillBytes(raw[16*i : 16*i+16])
	}
	return raw
}

func pack(launch, date, p, settings string, raw []byte, path string, out io.Writer) error {
	forecast, data, err := blockrecord.Pack(launch, date, p, settings, raw)
	if err != nil {
		return err
	}
	if err := os.WriteFile(path, data, 0600); err != nil {
		return fmt.Errorf("%w: %v", inconclusive, err)
	}
	_, err = fmt.Fprintln(out, forecast)
	return err
}

func replay(ctx context.Context, checker, launch, forecast string, r io.Reader, extra []string, out io.Writer) error {
	if len(extra)%4 != 0 {
		return errors.New("incomplete reuse request")
	}
	if len(extra) > 64 {
		return blockrecord.ErrLimit
	}
	for i := 0; i < len(extra); i += 4 {
		if _, err := blockrecord.ParseLaunch(extra[i]); err != nil {
			return err
		}
		if len(extra[i+1]) > 160 || len(extra[i+2]) > 3 || len(extra[i+3]) > 160 {
			return blockrecord.ErrLimit
		}
	}
	header, raw, err := blockrecord.Unpack(launch, forecast, r)
	if err != nil {
		return err
	}
	cmd := exec.CommandContext(ctx, checker, append([]string{launch, forecast, header}, extra...)...)
	cmd.Stdin = bytes.NewReader(raw)
	output, err := cmd.CombinedOutput()
	if err == nil && bytes.HasPrefix(output, []byte("accepted\n")) {
		rows := strings.Split(string(output), "\n")
		if len(rows) != len(extra)/4+2 || rows[len(rows)-1] != "" {
			return fmt.Errorf("%w: checker output length", inconclusive)
		}
		for i, row := range rows[1 : len(rows)-1] {
			f, err := blockrecord.ParseForecast(extra[4*i], row)
			if err != nil || f.Time.RatString() != extra[4*i+1] || fmt.Sprint(f.P) != extra[4*i+2] {
				return fmt.Errorf("%w: checker output binding", inconclusive)
			}
		}
		_, err = out.Write(output)
		return err
	}
	if ctx.Err() != nil {
		return fmt.Errorf("%w: %v", inconclusive, ctx.Err())
	}
	if cmd.ProcessState != nil && cmd.ProcessState.ExitCode() == 1 && bytes.HasPrefix(output, []byte("rejected:")) {
		return errors.New(string(bytes.TrimSpace(output)))
	}
	return fmt.Errorf("%w: checker %v: %s", inconclusive, err, output)
}

func run(args []string, out io.Writer) error {
	switch {
	case len(args) == 2 && args[0] == "fixture":
		fmt.Fprintln(out, fixtureLaunch)
		return pack(fixtureLaunch, "1/1099511627776", "8", fixtureHeader, fixture(), args[1], out)
	case len(args) == 7 && args[0] == "pack":
		f, err := os.Open(args[5])
		if err != nil {
			return fmt.Errorf("%w: %v", inconclusive, err)
		}
		defer f.Close()
		raw, err := io.ReadAll(io.LimitReader(f, blockrecord.MaxBytes+1))
		if err != nil {
			return fmt.Errorf("%w: %v", inconclusive, err)
		}
		if len(raw) > blockrecord.MaxBytes {
			return blockrecord.ErrLimit
		}
		return pack(args[1], args[2], args[3], args[4], raw, args[6], out)
	case len(args) == 3 && args[0] == "inspect":
		f, err := blockrecord.ParseForecast(args[1], args[2])
		if err != nil {
			return err
		}
		fmt.Fprintf(out, "unverified T=%s p=%d\n", f.Time.RatString(), f.P)
		for i, x := range f.Answer {
			fmt.Fprintf(out, "%s%d.%c=%s\n", []string{"x", "v"}[i/9], i%9/3, "xyz"[i%3], x.RatString())
		}
		return nil
	case len(args) == 4 && args[0] == "replay", len(args) >= 8 && args[0] == "reuse":
		f, err := os.Open(args[3])
		if err != nil {
			return fmt.Errorf("%w: %v", inconclusive, err)
		}
		defer f.Close()
		ctx, cancel := context.WithTimeout(context.Background(), 300*time.Second)
		defer cancel()
		return replay(ctx, filepath.Join(".lake", "build", "bin", "checkBlock"), args[1], args[2], f, args[4:], out)
	default:
		return errors.New("usage: blockcert fixture FILE | pack LAUNCH T P HEADER RAW FILE | inspect LAUNCH FORECAST | replay LAUNCH FORECAST FILE | reuse LAUNCH FORECAST FILE (NEW_LAUNCH T P DELTA)...")
	}
}

func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil {
		if errors.Is(err, inconclusive) {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		if errors.Is(err, blockrecord.ErrLimit) {
			fmt.Fprintln(os.Stderr, "inconclusive:", err)
			os.Exit(2)
		}
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
