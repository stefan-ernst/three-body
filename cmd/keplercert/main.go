// Command keplercert produces and replays one physical-time distance
// certificate for the TB-51 launch family or a scalar Kepler ellipse.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
)

func run(args []string, in io.Reader, out io.Writer) error {
	var r request
	fs := flag.NewFlagSet("keplercert", flag.ContinueOnError)
	fs.StringVar(&r.Time, "time", "", "required time, integer or fraction")
	fs.IntVar(&r.Bits, "bits", 10, "require full width <= 2^(-bits)")
	fs.StringVar(&r.Gap, "gap", "", "launch gap d (default 4294967296)")
	fs.StringVar(&r.Speed, "speed", "", "inner relative speed s (default 6/5)")
	cubic := fs.Bool("cubic", false, "use the corrected TB-53 tidal bound (gap >= 8)")
	scalar := fs.Bool("scalar", false, "ellipse only; supply -p, -q, -a, -nu")
	fs.StringVar(&r.P, "p", "", "scalar sine coordinate")
	fs.StringVar(&r.Q, "q", "", "scalar cosine coordinate")
	fs.StringVar(&r.A, "a", "", "scalar semimajor axis")
	fs.StringVar(&r.Nu, "nu", "", "scalar frequency")
	check := fs.Bool("check", false, "replay JSON from stdin against the supplied query")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 || r.Time == "" {
		return fmt.Errorf("supply -time and flags only; see -help")
	}
	r.Mode = "survivor"
	if *cubic {
		if *scalar {
			return fmt.Errorf("the cubic tide applies only to physical launches")
		}
		r.Mode = "cubic"
	}
	if *scalar {
		r.Mode = "scalar"
	}
	z, err := prepare(r)
	if err != nil {
		return err
	}
	if *check {
		var c certificate
		dec := json.NewDecoder(in)
		dec.DisallowUnknownFields()
		if err := dec.Decode(&c); err != nil {
			return err
		}
		if dec.Decode(new(any)) != io.EOF {
			return fmt.Errorf("expected exactly one certificate")
		}
		if err := z.replay(c); err != nil {
			return err
		}
		_, err = fmt.Fprintf(out, "accepted %s time=%s distance=[%s,%s]/2^%d width <= 2^(-%d) residual <= %s tidal_radius=%s\n",
			r.Mode, z.Time, c.Lo, c.Hi, c.Bits, z.Bits, c.Residual, c.Tide)
		return err
	}
	u, err := z.propose()
	if err != nil {
		return err
	}
	c, err := z.certify(u)
	if err != nil {
		return err
	}
	return json.NewEncoder(out).Encode(c)
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil && err != flag.ErrHelp {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
