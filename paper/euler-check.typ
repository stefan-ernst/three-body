#let title = [When does a vertical perturbation become visible?]
#let src = "https://github.com/stefan-ernst/three-body/blob/0e30c1a9b89d24716e672ea93241cff96b8f64a9/"
#let path = src + "cmd/eulercheck/"
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#546779")
#let amber = rgb("#9a4c10")
#let grid = rgb("#d5dfe3")
#let records = csv(bytes(read("../cmd/eulercheck/results.txt").split("\n").slice(6).join("\n")))
#let fine = records.filter(row => row.at(2) == "32768")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 21mm, top: 22mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) EULER RETURN  ·  SUPPORTING DATA]
    line(length: 100%, stroke: 0.4pt + muted)
  },
  footer: context {
    set text(size: 8.5pt, fill: muted)
    [Research note  ·  17 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]
  })
#set text(font: "Libertinus Serif", size: 11.5pt, fill: ink, lang: "en")
#set par(leading: 0.63em)
#show link: set text(fill: accent)
#show heading: set text(fill: accent)
#text(size: 18pt, weight: "bold")[#title]

Two equal masses orbit a third on a line that rotates in space. Give
the bodies a small vertical speed and adjust the radial speed to keep
the energy and angular momentum fixed. In five observed departures,
*each 256-fold reduction of the perturbation delayed detection by
101 orbital periods*. A calculation using just one linearized orbit
predicts about 100.92 periods per factor of 256.

#block(fill: rgb("#f4f8f8"), inset: 10pt, width: 100%)[
  #set text(size: 9pt)
  *First sampled crossing, in reference periods*
  #h(1fr) #text(fill: amber)[↑  No crossing by the cap]
  #v(3mm)
  #block(width: 100%, height: 57mm)[
    #let x(n) = 16mm + (n - 16) * 2.69mm
    #let y(j) = 49mm - j * 0.084mm
    #for j in (0, 128, 256, 384, 512) {
      place(top+left, dx: 0mm, dy: y(j)-1.3mm, box(width: 7mm, align(right, text(fill: muted, str(j)))))
      place(top+left, dx: 9mm, dy: y(j), line(length: 143mm, stroke: 0.5pt + grid))
    }
    #let last = 75 + 32 * 12.615488437
    #place(top+left, line(start: (x(16), y(75)), end: (x(48), y(last)), stroke: 1.3pt + accent))
    #for row in fine.slice(0, 7) {
      let n = int(row.at(1))
      let j = int(row.at(4))
      place(top+left, dx: x(n)-4mm, dy: 51mm, box(width: 8mm, align(center, str(n))))
      if float(row.at(7)) >= 0.001 {
        place(top+left, dx: x(n)-1.4mm, dy: y(j)-1.4mm, circle(radius: 1.4mm, fill: accent))
        place(top+left, dx: x(n)+2.4mm, dy: y(j)+0.5mm, text(weight: "bold", fill: accent, str(j)))
      } else {
        place(top+left, dx: x(n)-4mm, dy: y(j)-4.2mm, box(width: 8mm, align(center, text(size: 15pt, weight: "bold", fill: amber)[↑])))
      }
    }
  ]
  #align(center)[Perturbation exponent $n$; launch parameter $s=2^(-n)$]
  #text(fill: muted)[Dots: Cartesian simulations at both step sizes. Line: predicted slope anchored at the first crossing.]
]

We measured the norm of relative vertical position and speed
$(z/k,dot(z))$ at whole periods. The threshold was $10^(-3)$.
The linear return and both Cartesian runs gave the same first
crossing for every observed event. The two smallest perturbations
never reached threshold in the samples. *The planned requirement
to observe all seven crossings was not met.*

#set table(stroke: none, inset: (x: 6pt, y: 4pt), fill: (_, j) => if calc.even(j) { rgb("#eef4f4") })
#text(size: 10pt)[
#table(columns: (1fr, auto, auto, auto, auto), align: (left, right, right, right, right),
  table.header([*Launch*], [*Linear*], [*Cartesian*], [*Peak sampled norm*], [*Relative error*]),
  ..fine.enumerate().map(((i,r)) => {
    let hit = float(r.at(7)) >= 0.001
    (if i == 7 { [Control, $n=16$] } else { [$n=#r.at(1)$] },
     if hit { r.at(3) } else { [>512] }, if hit { r.at(4) } else { [>512] },
     r.at(7), r.at(8))
  }).flatten()
)]
#text(size: 9.3pt, fill: muted)[Peak and error use 32,768 steps per period. Error is the terminal vertical vector difference divided by the linear norm. The control uses a different mass ratio. #link(path+"results.txt")[Raw data] · #link(path+"README.md")[Method and code]]

#pagebreak()
= What the comparison establishes

*A fixed rational example.* With $G=1$, take $e=4/5$, $beta=59/500$,
$k=1/beta$, $m=k-1$, $mu=m/(8+m)$. Place two masses of 4 at
$(plus.minus k,0,0)$ and mass $m$ at the origin. Give the pair velocities
$(plus.minus v,plus.minus 1,mu w)$ and the third $(0,0,-(1-mu)w)$, where
$ v=e frac(1-mu s^2,1+mu s^2), quad w=frac(2e s,1+mu s^2). $
The rational identity $v^2+mu w^2=e^2$ fixes specific energy at
$-9/50$ and the spin per unit base mass is $(0,0,k)$. The compactness
inequalities of #link(src+"paper/launch-rows.pdf")[Launch relations §6]
hold. At $s=0$ this is a planar ellipse with period
$2pi k/(1-e^2)^(3/2)$. The control replaces $beta$ by $13/250$.

*One-turn bound.* Let $z$ be a base height minus the third height,
$r$ the planar half-base and $theta$ the true anomaly. The linearized
vertical equation for $y=z/r$ is
$ y'' + (1+7beta/(1+e cos theta)) y = 0, $
where primes refer to $theta$. See
#link("https://arxiv.org/abs/2308.00338")[Hu et al. (7.12), Thm 2.9(ii)].
At each full period $(y,y')=(z/k,dot(z)-e z/k)$. A grid of 281
mass ratios selected the most negative trace and the trace nearest
zero. A separate #link(path+"return.go")[integer calculation] bounded
both returns. Quadrant half-angles give rational coefficients. On
each of 256 cells, bound the defect of a degree-16 matrix polynomial
by the absolute sum of its coefficients, apply variation of constants
and compose with outward error bounds. The resulting trace intervals are
$ (-2.003019618210,-2.003019618209), quad (-0.002354,-0.002353). $
The Wronskian gives determinant one. The first return has a multiplier
$lambda approx -1.056481599447$ and upper-right entry greater than
0.036, so a pure vertical speed excites the growing mode. Its growth
predicts $frac(1,log_2 abs(lambda)) approx 12.6155$ periods per extra bit
of smallness. The other return is elliptic.

*Independent simulation.* Classical RK4 evolved the 18 Cartesian
entries at 16,384 and 32,768 steps per reference period. The maximum
relative terminal change on halving the step was $5.28 times 10^(-6)$
or less. Sampled normalized energy and spin deviations were below
$7.1 times 10^(-11)$ and $1.8 times 10^(-11)$. Exact equality is a
property of the rational launches; the simulation uses binary64.

The #link(path+"failed-fma.txt")[first run] failed even on the control.
A fused multiply-add broke exact cancellation of opposite forces.
An isolated test reproduced this. Rounding each product before summing
restored symmetry, checked at every step of the single replay.
#link(src+"PRIOR_WORK.md#tb-56--finite-check-of-the-euler-separation-mechanism")[Protocol and stopping rules].

The bound concerns the linear return. The nonlinear data support the
separation mechanism of #link(src+"paper/restart-tube.pdf")[R13 §9].
Extra Kepler identities exclude this direction on the exact ellipse;
the harder case where it survives all identities remains open.
