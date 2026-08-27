# GRLab — chart-level pseudo-Riemannian curvature in Lean 4

`GRLab` is the proof development behind a Palomar comparator entry. It builds the coordinate
tensor calculus a general relativist actually computes with — Christoffel symbols, the Riemann
tensor, the Ricci tensor, the scalar curvature and the Einstein tensor, as *literal index
formulas on a chart* — and then uses it to machine-check the standard exact solutions of the
Einstein field equations, vacuum and sourced alike.

* Toolchain: `leanprover/lean4:v4.32.0`; single dependency: Mathlib at `v4.32.0`.
* 17 modules, 4,431 lines. 189 public theorems and lemmas, 113 `private` helpers, 83
  definitions. **No `sorry`, no `native_decide`, no custom `axiom` anywhere in `GRLab/`.**
  Every compared declaration is checked with `#print axioms` and depends on exactly
  `[propext, Classical.choice, Quot.sound]`.
* Licence: Apache-2.0 (see `LICENSE`).

## What this library is for

The theorems proved here are **classical** — Schwarzschild (1916), Reissner (1916) and
Nordström (1918), Kottler (1918), Friedmann (1922) and Lemaître (1927), Jebsen (1921) and
Birkhoff (1923), Vaidya (1951), Kiselev (2003). No new mathematics is claimed, and none should
be read into the library.

The reason for proving them anyway is the *definitions*. Because Mathlib has no curvature at
all (grepped, below), every definition here had to be written from scratch, and a sign
convention, an index convention, a contraction convention or a computational method can each be
wrong in a way that no amount of Lean type-checking detects — Lean checks that a proof
establishes a statement, not that a definition means what its name says. Computing the standard
exact solutions with these definitions and getting the standard answers is what certifies them,
and the library is deliberately built so that several of those answers are *nonzero*: static de
Sitter has `R = 12/L²`, Reissner–Nordström has `R_θθ = Q²/r² ≠ 0`, Vaidya has
`R_vv = 2m′(v)/r²`, Kiselev has `R_θθ = −3wc r^{−(3w+1)}`. A curvature definition that was
accidentally identically zero would still have proved every *vacuum* theorem here; only the
nonvanishing ones exclude that.

So the library is a **proof of concept**, deliberately. Its purpose is forward-looking: later
work in the same programme — junction conditions, dynamical thin shells, sourced solutions — is
intended to be stated against these same definitions, and a reader of such a statement should
be able to trust the definitions because they were first certified here on solutions whose
answers are already known.

## Why the library exists

Mathlib v4.32.0 contains **no curvature of any kind**. Grepped case-insensitively across the
whole library at the pinned revision `81a5d257c8e410db227a6665ed08f64fea08e997` (tag `v4.32.0`),
`christoffel`, `leviCivita`/`levi_civita`, `riemannCurvature`, `curvatureTensor`, `ricci`,
`scalarCurvature`, `sectionalCurvature`, `Lorentzian` and `PseudoRiemannian` all return zero
hits. What Mathlib does have is:

* `Mathlib/Topology/VectorBundle/Riemannian.lean` — `structure RiemannianMetric`, whose `pos`
  field is literal positive-definiteness (`0 < inner b v v` for `v ≠ 0`). It cannot carry
  signature `(−,+,+,+)`, so it is unusable here;
* `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/` — a connection layer
  (`IsCovariantDerivativeOn`, `CovariantDerivative.torsion`, `IsMetricCompatible`) with no
  curvature and no Levi-Civita existence/uniqueness theorem;
* complete `deriv`/`HasDerivAt`/`fderiv` calculus and complete `Matrix` inverse, determinant
  and diagonal machinery.

So the primitives are all present and the geometry is entirely absent. `GRLab` builds the
geometry on the primitives.

## Conventions, and their textbook sources

Signature `(−,+,+,+)`; `G = c = 1`. For the static spherically symmetric charts the coordinates
are `x 0 = t`, `x 1 = r`, `x 2 = θ`, `x 3 = φ`; for Vaidya they are `(v, r, θ, φ)` and for FLRW
`(t, x, y, z)`. `∂_b` is `GRLab.pderiv b` and `g^{ab}` is Mathlib's `Matrix.inv` of `g x`.

| object | formula | source |
|---|---|---|
| `christoffel g x a b c` | `Γ^a_{bc} = ½ gᵃᵈ(∂_b g_{dc} + ∂_c g_{db} − ∂_d g_{bc})` | Wald (3.1.30), MTW (8.24), Carroll (3.27) |
| `riemann g x a b c d` | `R^a_{bcd} = ∂_c Γ^a_{db} − ∂_d Γ^a_{cb} + Γ^a_{ce}Γ^e_{db} − Γ^a_{de}Γ^e_{cb}` | Wald (3.2.3), Carroll (3.66) |
| `ricci g x b d` | `R_{bd} = R^a_{bad}` | contraction on the first and third slots |
| `scalarCurvature g x` | `R = gᵇᵈ R_{bd}` | |
| `einstein g x b d` | `G_{bd} = R_{bd} − ½ R g_{bd}` | |
| `stressEM g F x μ ν` | `T_{μν} = (1/4π)(F_{μα}F_ν{}^α − ¼ g_{μν} F_{αβ}F^{αβ})` | MTW (5.6), Wald (6.5.4) |

The convention is pinned in Lean from both sides. From below, `GRLab/Flat.lean`: a constant
metric has `Γ ≡ 0` and `R^a_{bcd} ≡ 0`, and `η^{bd}η_{bd} = 4` fixes the index placement. From
above, `GRLab/DeSitter.lean`: static de Sitter has `R = +12/L²` — positive, which is de Sitter
rather than anti-de Sitter, and which in the opposite overall sign convention would come out
negative. `GRLab/DeSitter.lean` also proves Minkowski-in-spherical-coordinates Ricci-flat,
which matters because that chart has nine nonvanishing entries in its 64-entry Christoffel
table (six distinct symbols up to the symmetry of the lower indices): getting zero there is a
statement about cancellation, not about an empty table.

Independently of Lean, every lemma statement was fixed **before** any proof was attempted by
two symbolic computations that had to agree: an independent ~90-line re-implementation of the
five index formulas in `sympy`, and a separate computer-algebra curvature engine. Receipts, per
metric: Reissner–Nordström Γ 64/64 (13 nonzero), Ricci 16/16 (4 nonzero), Einstein 16/16,
scalar agrees, 0 mismatches; ingoing Vaidya Γ 64/64 (15 nonzero), Ricci 16/16 (1 nonzero),
0 mismatches; flat FLRW compared through the chart-independent mixed tensor `G^μ_ν`, 16/16, scalar
residual exactly 0; static de Sitter `R_μν − (3/L²)g_μν = 0` in all 16 components with
`R = 12/L²`; Minkowski-spherical Ricci 16/16 zero and Riemann 256/256 zero.

For the hardest table — `GRLab/VaidyaChart.lean`, six tables, **304 scalar entries** — the
transcription step was machine-closed as well: a 30-line parser reads the `![…]` literals back
out of the `.lean` source, translates them to sympy, and symbolically diffs every entry against
the oracle. Result: *304 entries compared, 0 mismatches.* That check ran before the table was
written, so the proof was against a contract already known to be right.

## Module map

```
GRLab/Pderiv.lean          coordinate partial derivative ∂_b, + the fderiv bridge
GRLab/Curvature.lean       Γ, R^a_bcd, R_bd, R, G_bd, and the vacuum-equation equivalence
GRLab/Flat.lean            constant metric / Minkowski — pins the conventions from below
GRLab/StaticSpherical.lean ds² = −f dt² + f⁻¹dr² + r²dΩ² — metric, inverse, ∂g and Γ tables
GRLab/SSRicci.lean         ∂Γ tables, the sixteen Ricci components, ricci_ss
GRLab/SSEinstein.lean      the Ricci scalar R = 2A/r² − 2B, and G = Ric when R = 0
GRLab/Lapse.lean           one-variable calculus for the Schwarzschild / RN / SdS lapses
GRLab/Schwarzschild.lean   f = 1 − 2M/r  ⟹  Ric = 0, G = 0, R = 0; and Schwarzschild–de Sitter
GRLab/Birkhoff.lean        the uniqueness ODE in the areal static gauge
GRLab/ReissnerNordstrom.lean  the Maxwell sector and G_μν = 8π T_μν
GRLab/DeSitter.lean        static de Sitter; Minkowski in spherical coordinates
GRLab/Kiselev.lean         f = 1 − 2M/r − c r^{−(3w+1)}, a real-power radial profile
GRLab/VaidyaChart.lean     the ingoing Vaidya chart: metric, inverse, Γ and ∂Γ tables
GRLab/VaidyaGamma.lean     the Christoffel table for that chart
GRLab/Vaidya.lean          R_μν = (2m′(v)/r²) δ^v_μ δ^v_ν — rank-at-most-one null dust (rank one wherever m′(v) ≠ 0)
GRLab/FLRW.lean            spatially flat FLRW and the Friedmann equations
GRLab/Portable.lean        Mathlib-only restatement + rfl bridges
```

## The proof account

The account below describes the Lean proofs that are actually in this repository.

### `GRLab/Pderiv.lean` — the one primitive

`coordLine x b t = Function.update x b t` is the coordinate line through `x` in the `b`-th
direction, and

`pderiv b F x = deriv (fun t => F (coordLine x b t)) (x b)`

is the coordinate partial derivative: the derivative of the one-variable function obtained by
freezing every coordinate except the `b`-th. This is *literally* the textbook `∂F/∂x^b`, and it
is total — off the differentiable locus it returns Mathlib's `deriv` junk value `0`.

Making the partial derivative a one-variable `deriv` rather than a component of `fderiv` is the
design decision that makes the whole library tractable: every curvature computation becomes a
one-variable calculus problem, where Mathlib's `HasDerivAt` combinator API is complete and
fast, and the domain `Fin n → ℝ` needs no normed structure for the definition to typecheck.

The workhorse rule is `pderiv_eq_of_hasDerivAt`: to evaluate `∂_b F` at `x` it suffices to
exhibit a one-variable `φ` agreeing with the `b`-section of `F` *near* `x b`, plus a
`HasDerivAt` fact for `φ`. The "near" is essential — a curvature computation is only valid on
the open set where the metric is nondegenerate. `pderiv_eq_fderiv` is the fidelity bridge to
Mathlib's Fréchet derivative: for `F` differentiable at `x`,
`pderiv b F x = fderiv ℝ F x (Pi.single b 1)`.

### `GRLab/Curvature.lean` — the definitions, and what follows from their shape

A chart-level metric is `MetricFn n := (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`. No positivity is
assumed anywhere, which is exactly why Mathlib's `RiemannianMetric` cannot be reused. The five
curvature definitions are the index formulas in the table above, each a finite `Finset.sum` over
`Fin n`; `RicciFlatAt g x` is `∀ b d, ricci g x b d = 0`.

The lemmas here follow from the *shape* of the definitions by pure algebra: `christoffel_symm`
(torsion-freeness — the one place metric symmetry is used), `riemann_antisymm` and
`riemann_self`, `christoffel_eq_zero_of_const` and `riemann_eq_zero_of_christoffel_eq_zero` (the
flat case), `sum_inv_mul_metric` (`gᵇᵈg_{bd} = n`), `trace_einstein` (`gᵇᵈG_{bd} = (1 − n/2)R`),
and **`einstein_eq_zero_iff_ricciFlat`** — for `n ≠ 2`, `G_{bd} = 0` for all `b, d` iff
`R_{bd} = 0` for all `b, d`. That last is why "Ricci-flat" and "solves the vacuum equations" are
used interchangeably in general relativity, and it is proved here rather than assumed.

### `GRLab/StaticSpherical.lean`, `SSRicci.lean`, `SSEinstein.lean` — the general lapse

`ssMetric f x = diagonal ![−f(r), f(r)⁻¹, r², r² sin²θ]` carries an **arbitrary** lapse `f`.
Working with a general `f` rather than a specific rational function is a deliberate tractability
choice: `ring` and `field_simp` then see `f (x 1)`, `f₁ (x 1)`, `f₂ (x 1)` as *atoms*, so the
4×4×4 Christoffel expansion never blows up into rational-function normalisation, and every
specific solution afterwards is pure scalar algebra with no calculus.

`ssMetric_inv` exhibits the inverse as a right inverse (`Matrix.inv_eq_right_inv`) rather than
unfolding `Matrix.inv` into `Ring.inverse det • adjugate`. `pderiv_ssMetric` and
`christoffel_ss` are the 64-entry `∂g` and `Γ` tables. `ricci_ss` assembles the sixteen Ricci
components into

`R_tt = f(f″/2 + f′/r)`, `R_rr = −(f″/2 + f′/r)/f`, `R_θθ = 1 − f − rf′`,
`R_φφ = sin²θ (1 − f − rf′)`,

off-diagonal components vanishing for **every** lapse, and `scalarCurvature_ss` contracts it to
`R = 2A/r² − 2B` with `A := 1 − f − rf′` and `B := f″/2 + f′/r`.
`einstein_ss_of_scalarCurvature_eq_zero` records that `G = Ric` wherever `R = 0`, which is what
lets the Reissner–Nordström module read the Einstein tensor straight off the Ricci tensor.

Every named solution is then an instantiation. The bracket table, all proved in
`GRLab/Lapse.lean`, `DeSitter.lean` and `Kiselev.lean`:

| solution | `f` | `A` | `B` | `R` |
|---|---|---|---|---|
| Schwarzschild | `1 − 2M/r` | `0` | `0` | `0` |
| Reissner–Nordström | `1 − 2M/r + Q²/r²` | `Q²/r²` | `Q²/r⁴` | `0` |
| Schwarzschild–de Sitter | `1 − 2M/r − Λr²/3` | `Λr²` | `−Λ` | `4Λ` |
| static de Sitter | `1 − r²/L²` | `3r²/L²` | `−3/L²` | `12/L²` |
| Kiselev | `1 − 2M/r − c r^{−(3w+1)}` | `−3wc r^{−(3w+1)}` | `−(3/2)wc(3w+1) r^{−(3w+3)}` | `3wc(3w−1) r^{−(3w+3)}` |
| Minkowski (spherical) | `1` | `0` | `0` | `0` |

### `GRLab/Schwarzschild.lean` and `GRLab/Birkhoff.lean`

`schwarzschild_ricciFlat` carries **no calculus of its own**: it instantiates `ricci_ss` at
`f = 1 − 2M/r` and kills the two brackets with `schwLapse_areal` and `schwLapse_radial`.
`schwarzschild_einstein_eq_zero` comes from `einstein_eq_zero_iff_ricciFlat` at `n = 4`, not
from a second computation. `ricci_sds` proves Schwarzschild–de Sitter an Einstein space,
`R_{μν} = Λ g_{μν}`.

`Birkhoff.lean` formalises the uniqueness ODE. For the areal static chart `R_θθ = 1 − f − rf′`,
so `R_θθ = 0` is `rf′ + f − 1 = 0`, i.e. `d/dr[rf − r] = 0`. `areal_invariant_const` proves that
invariant constant on any **convex** set, via
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` with Lipschitz constant `0` — convexity
alone, no openness or connectedness hypothesis. `exists_mass_of_areal_vacuum` then produces the
mass. This is the **uniqueness direction of Birkhoff's theorem restricted to the areal-radius
static spherically symmetric gauge**, not the full theorem: staticity is assumed here, whereas
the genuine theorem derives it from the vacuum equations for a general, possibly time-dependent,
spherically symmetric metric.

### `GRLab/ReissnerNordstrom.lean` — the Einstein equation with the Maxwell stress tensor

The one place a stress-energy tensor is *defined*. `coulombF Q` is the Faraday tensor of the
Coulomb field `F = (Q/r²) dt ∧ dr`; `faradayUp`, `faradayInvariant` and `faradayContract` raise
and contract its indices with the inverse metric; `stressEM` is
`T_{μν} = (1/4π)(F_{μα}F_ν{}^α − ¼ g_{μν}F_{αβ}F^{αβ})`.

`faradayUp_coulomb` records that raising both indices with `g^{tt}g^{rr} = −1` flips the sign,
so `F^{tr} = −Q/r²`; `faradayInvariant_coulomb` gives `F_{αβ}F^{αβ} = −2Q²/r⁴`, negative as it
must be for a purely electric field. `reissnerNordstrom_scalarCurvature_eq_zero` is the
tracelessness of the electromagnetic stress tensor in four dimensions read off the geometry, and
it is what makes `einstein_rn_eq_ricci` available. The flagship
**`reissnerNordstrom_einstein_eq_maxwell`** then proves `G_{μν} = 8π T_{μν}` in all sixteen
components on the whole chart region.

Maxwell's own equations are **not** part of this: neither `∇_μ F^{μν} = 0` nor `dF = 0` is
stated or used anywhere in the library.

### `GRLab/VaidyaChart.lean`, `VaidyaGamma.lean`, `Vaidya.lean` — null dust

`vaidyaMetric m` is the ingoing Vaidya metric in Eddington–Finkelstein coordinates
`(v, r, θ, φ)`,

`ds² = −(1 − 2m(v)/r) dv² + 2 dv dr + r² dΩ²`,   with `g_{vr} = g_{rv} = +1`,

the only metric in the library that is neither static nor diagonal. Its inverse has `g^{vv} = 0`.
`ricci_vaidya_null_dust` proves

`R_{μν} = (2 m′(v)/r²) δ^v_μ δ^v_ν`,

of rank at most one and null (rank one wherever m′(v) ≠ 0). `vaidya_scalarCurvature_eq_zero` follows in three lines and no calculus: the
only nonvanishing Ricci component is `R_{vv}` and `g^{vv} = 0`, so the trace vanishes because
the Ricci tensor is *null* — the same mechanism that makes null dust traceless. `einstein_vaidya`
then gives the Einstein-tensor form, and `vaidya_ricciFlatAt_iff` says Vaidya is a vacuum exactly
where `m′(v) = 0`, i.e. degenerates to Schwarzschild precisely when the mass stops changing.

**The `C¹` hypothesis, stated explicitly because it is the point of this module.** `m` is
required only to be **once** differentiable near `v`: the hypothesis is
`∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s`, first derivative only, and **no second derivative of
`m` is requested by any theorem in this module**. That is not an accident and it is not free.
`GRLab.ricci` expands to `∑_a [∂_a Γ^a_{db} − ∂_d Γ^a_{ab} + (quadratic)]`, so the only
`v`-partials it ever requests are `∂_v Γ^v_{cd}` (the `a = v` row) and `∂_v Γ^a_{ab}` (the
trace). Enumerating the full `∂_v Γ` table before writing the Lean showed that exactly one entry
contains `m″`,

`∂_v Γ^r_{vv} = (r² m″ + r m′ − 4 m m′)/r³`,

and that slot is never reached. Writing the module the obvious way — a full `∂_v` table, as
`SSRicci` does for `∂_r` — would have needed an `m₂` atom and a `HasDerivAt m₁ (m₂ v) v`
hypothesis, silently weakening the theorem from "differentiable `m`" to "twice-differentiable
`m`". The split into `pderiv_vGamma_v_row` and `pderiv_vGamma_v_trace` is the fix. It matters
because the physically interesting Vaidya configurations glue across shells where `m` is `C¹`
but not `C²`, and a `C²` hypothesis would exclude exactly those.

### `GRLab/FLRW.lean` — the Friedmann equations

`flrwMetric a x = diagonal ![−1, a(t)², a(t)², a(t)²]`: spatially flat FLRW in Cartesian
comoving coordinates, `k = 0` only. `christoffel_flrw` and `ricci_flrw` give
`R_tt = −3ä/a` and `R_ii = aä + 2ȧ²`, and `einstein_flrw` assembles the Einstein tensor, from
which **`friedmann_first`** (`G_tt = 3(ȧ/a)²`) and **`friedmann_second`**
(`G_ii = −(2aä + ȧ²)`) are read off, with `einstein_flrw_offDiag` showing every off-diagonal
component vanishes — no momentum flux and no anisotropic stress.

No fluid is defined. Coupling these to a perfect fluid through `G_{μν} = 8π T_{μν}` is what
turns them into `H² = 8πρ/3` and the acceleration equation, and that coupling is not formalized
here. The open and closed FLRW charts are not treated.

### `GRLab/DeSitter.lean` and `GRLab/Kiselev.lean`

`deSitterStatic L = ssMetric (1 − r²/L²)` is the static patch. `ricci_deSitterStatic` proves
`R_{μν} = (3/L²) g_{μν}`, `deSitterStatic_scalarCurvature` gives `R = 12/L²`, and
`einstein_deSitterStatic` restates it as `G_{μν} = −(3/L²) g_{μν}`. `minkowskiSpherical` is
`ssMetric 1`, proved Ricci-flat, scalar-flat and Einstein-flat — the sanity check described
above.

`kiselev M c w = ssMetric (1 − 2M/r − c r^{−(3w+1)})` uses a **real** exponent, so the power is
`Real.rpow` and the whole module is stated on `r > 0`. `ricci_kiselev_thetaTheta` gives
`R_θθ = −3wc r^{−(3w+1)}`, nonzero whenever `w ≠ 0` and `c ≠ 0`, and
`kiselev_ricciFlat_of_w_eq_zero` proves the dust case `w = 0` Ricci-flat, since
`f = 1 − 2M/r − c/r` is Schwarzschild with mass `M + c/2`. Two further degenerations are
recorded but not proved as separate theorems: at **`w = 1/3`** the lapse is `1 − 2M/r − c/r²`,
which is Reissner–Nordström **with `Q² = −c`** — note the sign, which runs the opposite way to
the naive guess — and at `w = −1` it is Schwarzschild–de Sitter with `Λ = 3c`.

### `GRLab/Portable.lean` — the portability certificate

The whole chain is redefined from scratch under fresh short names — `pd`, `Chr`, `Rm`, `Rc`,
`Sc`, `Ein`, the Maxwell sector `FUp`/`FInv`/`FCon`/`Tem`/`coulF`, and the five metrics
`schwG`, `sdsG`, `rnG`, `dsG`, `vaidG`, `flrwG` — using nothing but Mathlib (`deriv`,
`Function.update`, `Finset.sum`, `Matrix.diagonal`, `Matrix.of`, `Matrix.inv`, `Real.sin`,
`Real.pi`, `HasDerivAt`, `nhds`), with no structures, no typeclasses and no `Prop`-valued
bundling. Every bridge to the library is closed by `rfl`, which is the proof that the
redefinitions are not merely analogous to the library's but **definitionally identical** to
them, and eight `…_selfContained` theorems state the headline results purely in those terms.

## Scope — what this library does not contain

* **`ricci_symm` (`R_{bd} = R_{db}`) is NOT proved in general.** For a Levi-Civita connection it
  reduces to `∂_b ∂_d log√|det g| = ∂_d ∂_b log√|det g|`, which needs the Jacobi formula for
  `∂ det g` and Clairaut's theorem — symmetry of second partials — for `pderiv`. Mathlib has the
  `fderiv` version (`second_derivative_symmetric`), but transporting it through `pderiv` is a
  genuine piece of work and was scoped out. For every metric treated, symmetry is instead
  *exhibited*: all sixteen components are computed and the off-diagonal ones shown to vanish.
* **The first and second Bianchi identities are not proved.** The first needs the same Clairaut
  input; the second needs it twice.
* **Curvature is defined chart-locally only.** There is no atlas, no manifold, no
  coordinate-independence theorem, and no maximal or global extension of any chart. That is the
  right scope for certifying junction-condition computations, which are always done in an
  explicit chart, but it is not a manifold theory.
* **No Maxwell equations.** The Reissner–Nordström module defines the Maxwell stress tensor and
  proves `G = 8πT`; it does not state or use `∇_μ F^{μν} = 0` or `dF = 0`.
* **No matter models, no energy conditions.** For Vaidya and FLRW no stress-energy tensor is
  defined at all; "null dust" and "perfect fluid" describe the *form* of the computed curvature,
  and are not formalized claims about matter.
* **FLRW is spatially flat only** (`k = 0`), in Cartesian comoving coordinates. **Vaidya is the
  ingoing chart only**, with `g_{vr} = +1`; the outgoing chart is a different metric and is not
  treated. **Kiselev is stated on `r > 0` only.**
* Horizons and coordinate poles are outside every statement: `r = 2M` for Schwarzschild, both
  Reissner–Nordström horizons, `r = L` for static de Sitter, and `sin θ = 0` everywhere.

## Traps recorded during construction

These cost build cycles and are recorded so they need not be rediscovered.

* **Mathlib's `ring` does not fail when it cannot close the goal.** It falls back to `ring_nf`,
  emits `Try this: [apply] ring_nf` as an *info* message, and **succeeds as a tactic**. So
  `first | ring | <fallback>` commits to the `ring` branch and never reaches any alternative,
  leaving a silently unsolved goal that surfaces only as "unsolved goals" at the theorem header.
  Use **`ring1`**, the atomic-failure version. The same hazard has a second form: a bare
  `rw [h]` succeeds whenever its pattern is present even if the goal is still open, so in an
  alternation every `(rw [h]; ring1)` pair must come **before** the corresponding bare `rw [h]`.
* **A `t₁ <;> t₂ <;> t₃` chain shares ONE heartbeat budget across every goal it produces.**
  Proving all sixteen Ricci components in one chain timed out at `maxHeartbeats 2000000`; the
  identical script split into sixteen separate declarations elaborates the whole set in under
  fifteen seconds at *default* heartbeats. Relatedly, raising `maxHeartbeats` made the 64-goal
  Christoffel table **slower** (17.7 s at the default 200000 against 34.7 s with a bump),
  because the limit changes elaborator search depth. Measure before bumping.
* **`first | exact …` can leave postponed metavariables.** An `exact` inside a `first`
  alternation may succeed while deferring elaboration, so the alternation commits on the
  strength of a goal that has not actually been solved. Prefer a explicit `exact` outside the
  alternation, or force elaboration before the branch is taken.
* **`fin_cases` emits raw `Fin.mk`, not `OfNat` literals.** The goal carries `⟨0, ⋯⟩ : Fin 4`,
  so `Matrix.cons_val_zero` never fires. Put `Fin.zero_eta`, `Fin.mk_one` and the
  `Fin.reduceFinMk` simproc in the simp set *before* the matrix and `ite` lemmas.
* **The `@[to_fun]` split is pervasive in v4.32.0.** `HasDerivAt.div`/`.mul`/`.inv`/`.pow` are
  stated for the Pi forms; the lambda versions are `HasDerivAt.fun_div`, `.fun_mul`, `.fun_inv`,
  `.fun_pow`. But `const_mul`, `mul_const`, `const_sub` and `sub_const` are *already* lambda
  form, and `HasDerivAt.neg` unifies with a lambda goal without a `fun_` variant. Check each
  combinator individually.
* **`convert h using 1` on a `HasDerivAt` goal emits instance-equality junk goals** when the
  combinators cross the algebra/module boundary. Use
  `HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x` instead.
* **`Matrix.nonsing_inv`, `Matrix.det_fin_four` and `HasDerivAt.const_div` do not exist.** Use
  `Matrix.inv_eq_right_inv`, `Matrix.det_diagonal` with `Fin.prod_univ_four`, and
  `(hasDerivAt_const x a).fun_div hd hx`.
* **An oracle-side trap, recorded because the whole method rests on the oracle.**
  `sympy.simplify` failed to reduce a Riemann component of *flat* space to zero: checking
  Minkowski in spherical coordinates, `R^r_{φφθ}` came back as
  `r*(sin(2θ)tan(θ) + cos(2θ) − 1)/(2 tan(θ))`, which is identically `0` but which `simplify`
  leaves alone (`trigsimp(expand_trig(·))` gets it). So a nonzero-*looking* oracle component is
  **not** evidence of nonzero curvature, and the cross-check protocol has a false-positive mode.
  When the oracle reports a single stray nonzero component, re-simplify before believing it.

## Provenance

The direction, the target statements and the choice of scope are the author's, and the author's
own validation-gated computer-algebra suite was used as the numeric and symbolic oracle against
which every lemma statement was fixed before any Lean proof was attempted. The mathematics is
classical. The Lean proof architecture — in particular the one-variable `pderiv` primitive, the
decision to compute the Ricci tensor for a general lapse before specialising, and the row+trace
split that keeps the Vaidya theorem `C¹` — and the computations themselves were developed by
automated agents under the author's direction. Verification was mechanical: clean rebuild
against Mathlib v4.32.0, `#print axioms` on every compared declaration, and a scan of the
library for `sorry`, `native_decide` and `axiom` declarations. No human expert other than the
author has reviewed the formalization.
