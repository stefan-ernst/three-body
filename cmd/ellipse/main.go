// Command ellipse generates or checks an eccentric Euler certificate.
// The exact launch and the error proof are in research/R20a-ellipse.md.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"

	"github.com/stefan-ernst/three-body/internal/exact"
)

type row struct {
	Re string `json:"re"`
	Im string `json:"im"`
}

type certificate struct {
	Time string `json:"time"`
	Bits int    `json:"bits"`
	Rows []row  `json:"rows"`
	Sine string `json:"sine"`
}

type answer struct {
	Time     string       `json:"time"`
	Bits     int          `json:"bits"`
	Position [3][3]string `json:"position"`
	Velocity [3][3]string `json:"velocity"`
}

func run(args []string, in io.Reader, out io.Writer) error {
	fs := flag.NewFlagSet("ellipse", flag.ContinueOnError)
	date := fs.String("time", "", "signed integer or fraction (required)")
	p := fs.Int("bits", 32, "joint state error at most 2^(-bits)")
	check := fs.Bool("check", false, "check a certificate on stdin and print the rational state")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 || *date == "" || *p < 0 {
		return fmt.Errorf("supply -time and nonnegative -bits")
	}
	t, err := exact.Fraction(*date)
	if err != nil {
		return err
	}
	// Keep the grid exponents and all loop counters representable.
	if *p > (int(^uint(0)>>1)-512)/4 || t.Num().BitLen() > (int(^uint(0)>>1)-512)/40 {
		return fmt.Errorf("query exceeds machine index range")
	}
	q := newQuery(t, *p)
	if !*check {
		return json.NewEncoder(out).Encode(q.build())
	}
	var c certificate
	dec := json.NewDecoder(in)
	dec.DisallowUnknownFields()
	if err := dec.Decode(&c); err != nil {
		return err
	}
	if dec.Decode(new(any)) != io.EOF {
		return fmt.Errorf("expected one certificate")
	}
	a, err := q.verify(c)
	if err != nil {
		return err
	}
	return json.NewEncoder(out).Encode(a)
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil && err != flag.ErrHelp {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

type query struct {
	time                *big.Rat
	p, depth, precision int
}

func newQuery(t *big.Rat, p int) query {
	m := new(big.Int).Quo(t.Num(), t.Denom()).BitLen() + 24
	return query{t, p, m, p + 10*m + 48}
}
