// Command horizon measures complete external processes, including certificate
// I/O. The Go and Lean programs must be built before starting the clock.
package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/csv"
	"flag"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"time"
)

const input = "cmd/powercert/testdata/spatial.txt"

var (
	bin     = flag.String("bin", ".lake/build/bin", "directory containing the four executables")
	repeats = flag.Int("runs", 5, "interleaved repetitions")
	limit   = flag.Duration("limit", 20*time.Second, "wall limit for each child")
	short   = flag.Bool("short", false, "smoke run")
)

type job struct {
	times []int
	bits  int
}

type sample struct {
	method                        string
	degree, work, accuracy, steps int
	produce, check, output        time.Duration
	inspect, query, mem           int64
	bytes                         int
	hash, status                  string
	intervals                     []interval
}

type interval struct{ lo, hi *big.Rat }

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func (s *sample) process(producer bool, name string, args ...string) []byte {
	ctx, cancel := context.WithTimeout(context.Background(), *limit)
	defer cancel()
	cmd := exec.CommandContext(ctx, filepath.Join(*bin, name), args...)
	cmd.Env = append(os.Environ(), "GOMAXPROCS=1", "LEAN_NUM_THREADS=1")
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	begin := time.Now()
	err := cmd.Run()
	elapsed := time.Since(begin)
	if producer {
		s.produce = elapsed
	} else {
		s.check = elapsed
	}
	if cmd.ProcessState == nil {
		must(err)
	}
	peak := cmd.ProcessState.SysUsage().(*syscall.Rusage).Maxrss
	if runtime.GOOS == "linux" {
		peak *= 1024
	}
	s.mem = max(s.mem, peak)
	if ctx.Err() != nil {
		s.status = "timeout-" + name
		return nil
	}
	if err != nil {
		panic(fmt.Sprintf("%s: %v %s", name, err, stderr.String()))
	}
	for _, m := range strings.Fields(stderr.String()) {
		k, v, ok := strings.Cut(m, "=")
		if !ok {
			continue
		}
		n, err := strconv.ParseInt(v, 10, 64)
		must(err)
		switch k {
		case "inspect_ns":
			s.inspect += n
		case "query_ns":
			s.query += n
		case "steps":
			s.steps = int(n)
		}
	}
	return stdout.Bytes()
}

func parse(s string) *big.Rat {
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		panic(s)
	}
	return r
}

func pow(p int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(p)) }

// Round outward to p+4 places, then check containment and full width
// with rationals. Emit the two signed numerators (the exponent is shared).
func dyadic(x interval, p int) string {
	q := pow(p + 4)
	floor := func(a *big.Rat) *big.Int {
		n := new(big.Int).Mul(a.Num(), q)
		return n.Div(n, a.Denom())
	}
	l := floor(x.lo)
	r := floor(new(big.Rat).Neg(x.hi))
	r.Neg(r)
	if x.lo.Cmp(x.hi) > 0 || new(big.Rat).SetFrac(l, q).Cmp(x.lo) > 0 ||
		new(big.Rat).SetFrac(r, q).Cmp(x.hi) < 0 || new(big.Int).Sub(r, l).Cmp(big.NewInt(16)) > 0 {
		panic("dyadic check failed")
	}
	return l.String() + ":" + r.String()
}

func (s *sample) record(cert []byte) {
	s.bytes = len(cert)
	s.hash = fmt.Sprintf("%x", sha256.Sum256(cert))
}

func spatial(j job, method, path string) sample {
	s := sample{method: method, status: "ok"}
	t := j.times[len(j.times)-1]
	exp := max(0, big.NewInt(int64(t)).BitLen()-1)
	// Equal physical defect budgets: the chain carries an extra factor 4.
	s.accuracy = j.bits + exp + 8
	s.degree = (s.accuracy + 14) / 8
	s.work = s.accuracy + 36
	args := []string{"-spatial", input}
	check := []string{"--timing", input, path}
	name := "checkSpatial"
	if method == "chain" {
		s.accuracy += 2
		s.degree = (s.accuracy + 18) / 3
		s.work = s.accuracy + 24 + exp
		args = append(args, "-chain", strconv.Itoa(t))
		check = []string{input, path, strconv.Itoa(j.bits)}
		name = "checkChain"
	}
	for _, t := range j.times {
		if method == "chain" {
			check = append(check, strconv.Itoa(t))
		} else {
			check = append(check, "0", "1", strconv.Itoa(t), strconv.Itoa(j.bits))
		}
	}
	args = append(args, "-degree", strconv.Itoa(s.degree), "-work", strconv.Itoa(s.work), "-accuracy", strconv.Itoa(s.accuracy))
	data := s.process(true, "powercert", args...)
	if s.status != "ok" {
		return s
	}
	begin := time.Now()
	must(os.WriteFile(path, data, 0600))
	s.produce += time.Since(begin)
	s.record(data)
	ans := s.process(false, name, check...)
	if s.status != "ok" {
		return s
	}
	begin = time.Now()
	lines := strings.Split(strings.TrimSpace(string(ans)), "\n")
	if len(lines) != 2*len(j.times) || s.inspect == 0 && t > 0 || s.query == 0 {
		panic("incomplete check")
	}
	for k, t := range j.times {
		if lines[2*k] != fmt.Sprintf("accepted pair=0,1 T=%d width ≤ 2^(-%d)", t, j.bits) {
			panic(lines[2*k])
		}
		l, r, _ := strings.Cut(strings.Trim(lines[2*k+1], "[]"), ", ")
		s.intervals = append(s.intervals, interval{parse(l), parse(r)})
	}
	s.output = time.Since(begin)
	return s
}

// Independent adjacent-cubic test (DistanceCertificate.Query.check)
// for the tagged parabolic control with masses 1,2,3.
func control(j job) sample {
	t := j.times[0]
	s := sample{method: "cubic", status: "ok", work: j.bits}
	raw := s.process(true, "parabolic", "-time", strconv.Itoa(t), "-bits", strconv.Itoa(j.bits), "1", "2", "3")
	if s.status != "ok" {
		return s
	}
	s.record(raw)
	begin := time.Now()
	var l, r, q, u big.Int
	var p int
	_, err := fmt.Sscanf(string(raw), "[%d/%d, %d/%d)\nwidth = 2^(-%d); comparisons = %d", &l, &q, &r, &u, &p, &s.steps)
	must(err)
	k := new(big.Int).Sub(&l, &q)
	rhs := new(big.Int).SetInt64(int64(t))
	rhs.Mul(rhs, rhs).Mul(rhs, big.NewInt(54)).Lsh(rhs, uint(3*j.bits))
	lhs := func(a *big.Int) *big.Int {
		b := new(big.Int).Mul(&q, big.NewInt(3))
		b.Add(b, a)
		return b.Mul(b, b).Mul(b, a).Lsh(b, 1)
	}
	if k.Sign() < 0 || p != j.bits || q.Cmp(pow(p)) != 0 || q.Cmp(&u) != 0 || new(big.Int).Sub(&r, &l).Cmp(big.NewInt(1)) != 0 ||
		lhs(k).Cmp(rhs) > 0 || lhs(new(big.Int).Add(k, big.NewInt(1))).Cmp(rhs) <= 0 {
		panic("cubic check")
	}
	s.intervals = []interval{{new(big.Rat).SetFrac(&l, &q), new(big.Rat).SetFrac(&r, &q)}}
	s.check = time.Since(begin)
	return s
}

func (s sample) write(w *csv.Writer, j job, run int) {
	var dyads []string
	widest := new(big.Rat)
	for _, x := range s.intervals {
		start := time.Now()
		dyads = append(dyads, dyadic(x, j.bits))
		s.output += time.Since(start)
		d := new(big.Rat).Sub(x.hi, x.lo)
		if widest.Cmp(d) < 0 {
			widest = d
		}
	}
	total := s.produce + s.check + s.output
	width, _ := widest.Float64()
	values := []any{run, s.method, j.times[len(j.times)-1], j.bits, len(j.times), s.status, s.degree, s.work, s.accuracy, s.steps,
		s.produce.Nanoseconds(), s.check.Nanoseconds(), s.inspect, s.query, s.output.Nanoseconds(), total.Nanoseconds(), s.mem, s.bytes, width, s.hash, strings.Join(dyads, ";")}
	var fields []string
	for _, v := range values {
		fields = append(fields, fmt.Sprint(v))
	}
	must(w.Write(fields))
	w.Flush()
	must(w.Error())
}

func main() {
	flag.Parse()
	if *repeats < 1 || *limit <= 0 || flag.NArg() != 0 {
		panic("invalid options")
	}
	dir, err := os.MkdirTemp("", "horizon")
	must(err)
	defer os.RemoveAll(dir)
	w := csv.NewWriter(os.Stdout)
	must(w.Write(strings.Split("run,method,T,p,count,status,degree,work,accuracy,steps,generate_ns,checker_ns,inspect_ns,query_ns,output_ns,total_ns,rss_bytes,cert_bytes,max_width,sha256,dyadic_p_plus_4", ",")))
	times := []int{0}
	for e := 0; e <= 20; e++ {
		times = append(times, 1<<e)
	}
	var jobs []job
	for _, t := range times {
		if t <= 256 || t == 1<<20 {
			jobs = append(jobs, job{[]int{t}, 64})
		}
	}
	jobs = append(jobs, job{times, 64})
	for _, p := range []int{32, 128, 256} {
		jobs = append(jobs, job{[]int{1}, p})
	}
	if *short {
		jobs = []job{{[]int{1}, 32}, {[]int{0, 1, 2}, 32}}
	}
	for run := 1; run <= *repeats; run++ {
		for k, j := range jobs {
			if len(j.times) == 1 {
				control(j).write(w, j, run)
			}
			methods := []string{"direct", "chain"}
			if (run+k)%2 == 0 {
				methods[0], methods[1] = methods[1], methods[0]
			}
			var prev sample
			for _, method := range methods {
				s := spatial(j, method, filepath.Join(dir, "proposal"))
				if prev.status == "ok" && s.status == "ok" {
					for i, x := range prev.intervals {
						y := s.intervals[i]
						if x.lo.Cmp(y.hi) > 0 || y.lo.Cmp(x.hi) > 0 {
							panic("disjoint certified intervals")
						}
					}
				}
				s.write(w, j, run)
				prev = s
			}
		}
	}
}
