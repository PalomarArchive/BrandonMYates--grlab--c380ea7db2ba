/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.VaidyaChart

/-!
# Christoffel symbols of the ingoing Vaidya chart, and their partial derivatives

This file proves every table fixed in `GRLab/VaidyaChart.lean`:

* `pderiv_vaidyaMetric` — the 64 first partials `∂_b g_{dc}` of

    `ds² = −(1 − 2m(v)/r) dv² + 2 dv dr + r² dθ² + r² sin²θ dφ²`;

* `christoffel_vaidya` — the 64 Christoffel symbols `Γ^a_{bc} = vGamma m m₁ x a b c`;
* `pderiv_vGamma_phi` — axisymmetry, `∂_φ Γ = 0`;
* `pderiv_vGamma_v_row` and `pderiv_vGamma_v_trace` — the two advanced-time slices
  `∂_v Γ^v_{cd}` and `∂_v Γ^a_{ab}`;
* `pderiv_vGamma_r` and `pderiv_vGamma_th` — the full 64-entry `∂_r Γ` and `∂_θ Γ` tables.

## Why row + trace and not a full `∂_v` table

`GRLab.ricci` expands to `∑_a [∂_a Γ^a_{db} − ∂_d Γ^a_{ab} + (quadratic)]`, so the only
`v`-partials it ever asks for are the `a = v` **row** `∂_v Γ^v_{cd}` and the **trace**
`∂_v Γ^a_{ab}`.  Neither contains `m′`, so neither needs `m″`.  The single entry of the
*full* `∂_v` table that would need `m″` is `∂_v Γ^r_{vv} = (r²m″ + r m′ − 4m m′)/r³`, and it
is never reached.  This is exactly what lets the whole development assume only that `m` is
**once** differentiable — the honest hypothesis for the Vaidya solution.  Accordingly no
theorem in this file takes a second-derivative hypothesis.

## Method

Identical to `GRLab/StaticSpherical.lean` and `GRLab/SSRicci.lean`: `m (x 0)` and `m₁ (x 0)`
are carried as independent atoms, every coordinate section of every table entry is a
globally defined one-variable function, so the global evaluation rule
`pderiv_eq_of_hasDerivAt'` applies with no neighbourhood bookkeeping, and the 64-way index
split reduces to a handful of one-variable `HasDerivAt` shapes.

All values were fixed *before* any proof was attempted by an independent sympy computation
of `GRLab`'s exact index formulas, cross-checked component-by-component against
a separate computer-algebra curvature engine: 64/64 Christoffel symbols, 16/16 Ricci components,
16/16 Einstein components, zero mismatches.  See `GRLab/VaidyaChart.lean`.
-/

namespace GRLab

open Matrix Filter Topology

/-! ## One-variable derivative shapes

The `r`-sections of the Vaidya tables are constants over powers of `r` plus linear terms;
the `θ`-sections are the three trigonometric shapes already familiar from `GRLab.SSRicci`.
`GRLab.Lapse`'s inverse-power helpers are `private` to that module, so they are restated
here. -/

/-- `d/ds (a / s) = −a/s²`. -/
private lemma hasDerivAt_vConstDiv (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => a / s) (-(a / r ^ 2)) r :=
  ((hasDerivAt_const r a).fun_div (hasDerivAt_id' r) hr).congr_deriv (by
    field_simp
    ring1)

/-- `d/ds (a / s²) = −2a/s³`. -/
private lemma hasDerivAt_vConstDivSq (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => a / s ^ 2) (-(2 * a / r ^ 3)) r :=
  ((hasDerivAt_const r a).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv (by
    norm_num
    field_simp)

/-- `d/ds (a / s³) = −3a/s⁴`. -/
private lemma hasDerivAt_vConstDivCube (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => a / s ^ 3) (-(3 * a / r ^ 4)) r :=
  ((hasDerivAt_const r a).fun_div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)).congr_deriv (by
    norm_num
    field_simp)

/-- `d/dr (1/r) = −1/r²`. -/
private lemma hasDerivAt_vOneDivR {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s) (-(1 / r ^ 2)) r :=
  ((hasDerivAt_const r (1 : ℝ)).fun_div (hasDerivAt_id' r) hr).congr_deriv (by
    field_simp
    ring1)

/-- `d/dθ (c sin²θ) = 2c sinθ cosθ`. -/
private lemma hasDerivAt_vConstMulSinSq (c y : ℝ) :
    HasDerivAt (fun t : ℝ => c * Real.sin t ^ 2) (2 * c * Real.sin y * Real.cos y) y :=
  (((Real.hasDerivAt_sin y).fun_pow 2).const_mul c).congr_deriv (by push_cast; ring1)

/-- `d/dθ (−c sin²θ) = −2c sinθ cosθ`. -/
private lemma hasDerivAt_vNegConstMulSinSq (c y : ℝ) :
    HasDerivAt (fun t : ℝ => -(c * Real.sin t ^ 2))
      (-(2 * c * Real.sin y * Real.cos y)) y :=
  (hasDerivAt_vConstMulSinSq c y).fun_neg

/-- `d/dθ (−sinθ cosθ) = sin²θ − cos²θ`. -/
private lemma hasDerivAt_vNegSinCos (y : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.sin t * Real.cos t))
      (Real.sin y ^ 2 - Real.cos y ^ 2) y :=
  (((Real.hasDerivAt_sin y).fun_mul (Real.hasDerivAt_cos y)).fun_neg).congr_deriv (by ring1)

/-- `d/dθ (cosθ/sinθ) = −1/sin²θ`. -/
private lemma hasDerivAt_vCot {y : ℝ} (hs : Real.sin y ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin y ^ 2)) y :=
  ((Real.hasDerivAt_cos y).fun_div (Real.hasDerivAt_sin y) hs).congr_deriv (by
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq y])

/-- A section that is constant along the `b`-th coordinate line has vanishing `b`-partial. -/
private lemma v_pderiv_of_const {b : Fin 4} {F : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (h : ∀ t, F (coordLine x b t) = F x) : pderiv b F x = 0 :=
  pderiv_eq_of_hasDerivAt' h (hasDerivAt_const (x b) (F x))

/-! ## The sixteen sections of the four independent metric components

`g_{vv} = −(1 − 2m(v)/r)` depends on `v` and `r`; `g_{vr} = g_{rv} = 1` and `g_{rr} = 0` are
constants; `g_{θθ} = r²` depends on `r`; `g_{φφ} = r² sin²θ` depends on `r` and `θ`. -/

section Sections

variable {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- `∂_v g_{vv} = 2m′/r`. -/
private lemma v_dvv_0 (hd : HasDerivAt m (m₁ (x 0)) (x 0)) :
    pderiv 0 (fun y => -(1 - 2 * m (y 0) / y 1)) x = 2 * m₁ (x 0) / x 1 :=
  pderiv_eq_of_hasDerivAt' (fun _ => by simp)
    ((((hd.const_mul 2).div_const (x 1)).const_sub 1).neg.congr_deriv (by ring1))

/-- `∂_r g_{vv} = −2m/r²`. -/
private lemma v_dvv_1 (hr : x 1 ≠ 0) :
    pderiv 1 (fun y => -(1 - 2 * m (y 0) / y 1)) x = -(2 * m (x 0) / (x 1) ^ 2) :=
  pderiv_eq_of_hasDerivAt' (fun _ => by simp)
    (((hasDerivAt_vConstDiv (2 * m (x 0)) hr).const_sub 1).neg.congr_deriv (by ring1))

/-- `∂_θ g_{vv} = 0`. -/
private lemma v_dvv_2 : pderiv 2 (fun y => -(1 - 2 * m (y 0) / y 1)) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

/-- `∂_φ g_{vv} = 0`. -/
private lemma v_dvv_3 : pderiv 3 (fun y => -(1 - 2 * m (y 0) / y 1)) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

/-- `∂_v g_{θθ} = 0`. -/
private lemma v_dhh_0 : pderiv 0 (fun y => (y 1) ^ 2) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

/-- `∂_r g_{θθ} = 2r`. -/
private lemma v_dhh_1 : pderiv 1 (fun y => (y 1) ^ 2) x = 2 * x 1 := by
  refine pderiv_eq_of_hasDerivAt' (φ := fun t => t ^ 2) (fun _ => by simp) ?_
  simpa using hasDerivAt_pow 2 (x 1)

/-- `∂_θ g_{θθ} = 0`. -/
private lemma v_dhh_2 : pderiv 2 (fun y => (y 1) ^ 2) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

/-- `∂_φ g_{θθ} = 0`. -/
private lemma v_dhh_3 : pderiv 3 (fun y => (y 1) ^ 2) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

/-- `∂_v g_{φφ} = 0`. -/
private lemma v_dpp_0 : pderiv 0 (fun y => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

/-- `∂_r g_{φφ} = 2r sin²θ`. -/
private lemma v_dpp_1 :
    pderiv 1 (fun y => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x = 2 * x 1 * Real.sin (x 2) ^ 2 := by
  refine pderiv_eq_of_hasDerivAt'
    (φ := fun t => t ^ 2 * Real.sin (x 2) ^ 2) (fun _ => by simp) ?_
  simpa using (hasDerivAt_pow 2 (x 1)).mul_const (Real.sin (x 2) ^ 2)

/-- `∂_θ g_{φφ} = 2r² sinθ cosθ`. -/
private lemma v_dpp_2 : pderiv 2 (fun y => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x
    = 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) := by
  refine pderiv_eq_of_hasDerivAt'
    (φ := fun t => x 1 ^ 2 * Real.sin t ^ 2) (fun _ => by simp) ?_
  exact (hasDerivAt_vConstMulSinSq (x 1 ^ 2) (x 2)).congr_deriv (by ring1)

/-- `∂_φ g_{φφ} = 0`. -/
private lemma v_dpp_3 : pderiv 3 (fun y => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x = 0 :=
  v_pderiv_of_const (fun _ => by simp)

end Sections

/-! ## The metric partial derivatives -/

/-- **All sixty-four first partial derivatives of the Vaidya metric.**
`∂_b g_{dc} = vDMetric m m₁ x b d c`, for any mass function `m` differentiable at the
advanced time `v = x 0` with derivative `m₁ v`, at any radius `r = x 1 ≠ 0`.

The nonzero entries are `∂_v g_{vv} = 2m′/r`, `∂_r g_{vv} = −2m/r²`, `∂_r g_{θθ} = 2r`,
`∂_r g_{φφ} = 2r sin²θ` and `∂_θ g_{φφ} = 2r² sinθ cosθ`. -/
theorem pderiv_vaidyaMetric {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (hr : x 1 ≠ 0) (b d c : Fin 4) :
    pderiv b (fun y => vaidyaMetric m y d c) x = vDMetric m m₁ x b d c := by
  fin_cases b <;> fin_cases d <;> fin_cases c <;>
    simp only [vDMetric, vaidyaMetric_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pderiv_const, v_dvv_0 hd, v_dvv_1 hr, v_dvv_2, v_dvv_3,
      v_dhh_0, v_dhh_1, v_dhh_2, v_dhh_3, v_dpp_0, v_dpp_1, v_dpp_2, v_dpp_3]

/-! ## The Christoffel table

One declaration per value of the upper index `a`.  That is not cosmetic: a single
`fin_cases a <;> fin_cases b <;> fin_cases c <;> … <;> field_simp` chain shares one
heartbeat budget across all 64 goals, which is what timed out the analogous static-spherical
computation; see the trap notes in `README.md`.  Unlike the static-spherical chart the inverse
metric here is **not** diagonal (`g^{vr} = g^{rv} = 1`, `g^{rr} = 1 − 2m/r`, `g^{vv} = 0`),
so for `a ∈ {v, r}` two terms of the `∑ d` survive. -/

section Christoffel

variable {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- The `a = v` row of the Christoffel table. -/
private theorem christoffel_vaidya_v (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b c : Fin 4) :
    christoffel (vaidyaMetric m) x 0 b c = vGamma m m₁ x 0 b c := by
  unfold christoffel
  rw [vaidyaMetric_inv hr hs]
  simp only [Fin.sum_univ_four, pderiv_vaidyaMetric hd hr]
  fin_cases b <;> fin_cases c <;>
    simp only [vGamma, vDMetric, vaidyaInv, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    field_simp
  all_goals ring1

/-- The `a = r` row of the Christoffel table. -/
private theorem christoffel_vaidya_r (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b c : Fin 4) :
    christoffel (vaidyaMetric m) x 1 b c = vGamma m m₁ x 1 b c := by
  unfold christoffel
  rw [vaidyaMetric_inv hr hs]
  simp only [Fin.sum_univ_four, pderiv_vaidyaMetric hd hr]
  fin_cases b <;> fin_cases c <;>
    simp only [vGamma, vDMetric, vaidyaInv, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    field_simp
  all_goals ring1

/-- The `a = θ` row of the Christoffel table. -/
private theorem christoffel_vaidya_th (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b c : Fin 4) :
    christoffel (vaidyaMetric m) x 2 b c = vGamma m m₁ x 2 b c := by
  unfold christoffel
  rw [vaidyaMetric_inv hr hs]
  simp only [Fin.sum_univ_four, pderiv_vaidyaMetric hd hr]
  fin_cases b <;> fin_cases c <;>
    simp only [vGamma, vDMetric, vaidyaInv, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    field_simp
  all_goals ring1

/-- The `a = φ` row of the Christoffel table. -/
private theorem christoffel_vaidya_ph (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b c : Fin 4) :
    christoffel (vaidyaMetric m) x 3 b c = vGamma m m₁ x 3 b c := by
  unfold christoffel
  rw [vaidyaMetric_inv hr hs]
  simp only [Fin.sum_univ_four, pderiv_vaidyaMetric hd hr]
  fin_cases b <;> fin_cases c <;>
    simp only [vGamma, vDMetric, vaidyaInv, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    field_simp
  all_goals ring1

end Christoffel

/-- **The Christoffel symbols of the ingoing Vaidya metric.**

`christoffel (vaidyaMetric m) x = vGamma m m₁ x` wherever `r ≠ 0` and `sin θ ≠ 0` and `m` is
differentiable at `v`.  Note that — unlike `GRLab.christoffel_ss` — there is **no horizon
condition**: the ingoing Eddington–Finkelstein chart is regular across `r = 2m(v)`, which is
the whole point of using it.  The only analytic input is one `HasDerivAt` fact about the
mass function. -/
theorem christoffel_vaidya {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (a b c : Fin 4) :
    christoffel (vaidyaMetric m) x a b c = vGamma m m₁ x a b c := by
  fin_cases a
  · exact christoffel_vaidya_v hd hr hs b c
  · exact christoffel_vaidya_r hd hr hs b c
  · exact christoffel_vaidya_th hd hr hs b c
  · exact christoffel_vaidya_ph hd hr hs b c

/-! ## Partial derivatives of the Christoffel table -/

/-- Along a direction that moves none of `v`, `r`, `θ`, the whole Christoffel table is
constant. -/
private lemma vGamma_coordLine_of_ne (m m₁ : ℝ → ℝ) (x : Fin 4 → ℝ) (b : Fin 4)
    (h0 : (0 : Fin 4) ≠ b) (h1 : (1 : Fin 4) ≠ b) (h2 : (2 : Fin 4) ≠ b) (t : ℝ) :
    vGamma m m₁ (coordLine x b t) = vGamma m m₁ x := by
  simp only [vGamma, coordLine_of_ne h0, coordLine_of_ne h1, coordLine_of_ne h2]

/-- **The chart is axisymmetric**: no Christoffel symbol depends on `φ`. -/
theorem pderiv_vGamma_phi (m m₁ : ℝ → ℝ) (x : Fin 4 → ℝ) (a c d : Fin 4) :
    pderiv 3 (fun y => vGamma m m₁ y a c d) x = 0 :=
  pderiv_eq_of_hasDerivAt' (φ := fun _ => vGamma m m₁ x a c d)
    (fun t => by
      rw [vGamma_coordLine_of_ne m m₁ x 3 (by decide) (by decide) (by decide) t])
    (hasDerivAt_const _ _)

/-- `∂_v Γ^v_{cd}` — the `a = v` row of the advanced-time table.

Only `∂_v Γ^v_{vv} = m′/r²` is nonzero.  No second derivative of `m` is involved: the one
entry of the *full* `∂_v` table that would need `m″` is `∂_v Γ^r_{vv}`, and it lies outside
both this row and the trace below. -/
theorem pderiv_vGamma_v_row {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (c d : Fin 4) :
    pderiv 0 (fun y => vGamma m m₁ y 0 c d) x = vDGammaV m₁ x c d := by
  fin_cases c <;> fin_cases d <;>
    simp only [vGamma, vDGammaV, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hd.div_const ((x 1) ^ 2))
    | exact v_pderiv_of_const (fun _ => by simp)

/-- `∂_v Γ^a_{ab}` — the trace of the advanced-time table.

Only `∂_v Γ^v_{vv} = m′/r²` and `∂_v Γ^r_{rv} = −m′/r²` are nonzero, and they cancel: that
cancellation is the statement that `√|g| = r² sinθ` does not depend on `v`. -/
theorem pderiv_vGamma_v_trace {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt m (m₁ (x 0)) (x 0)) (a b : Fin 4) :
    pderiv 0 (fun y => vGamma m m₁ y a a b) x = vDGammaVtr m₁ x a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [vGamma, vDGammaVtr, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hd.div_const ((x 1) ^ 2))
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hd.div_const ((x 1) ^ 2)).neg
    | exact v_pderiv_of_const (fun _ => by simp)

/-! ### The radial table

One declaration per value of the upper index `a`, and here that split is **forced**, not just
a heartbeat optimisation.  In a `first | exact … | exact …` alternation over
`pderiv_eq_of_hasDerivAt'`, the branch is selected by unifying the *derivative value* `c`
alone; the section-equality argument `(fun _ => by simp)` is a nested tactic block whose
"unsolved goals" is **logged, not thrown**, so `first` has already committed by the time it
fails and never backtracks.  (A failing `ring1` inside `congr_deriv` *does* throw and does
backtrack — the two behave differently.  Appending `done` to the `simp` does not help: it is
logged the same way.)  Across the full table both `Γ^v_{θθ} = −r` and `Γ^r_{θθ} = −r + 2m`
have `∂_r = −1`, and both `Γ^v_{φφ}` and `Γ^r_{φφ}` have `∂_r = −sin²θ`, so a single 64-way
alternation silently applies the `a = v` witness to the `a = r` goals.  Splitting by `a`
makes the derivative values within each block pairwise distinct, which restores selection. -/

section DGammaR

variable {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- `∂_r Γ^v_{cd}` — the `a = v` block of the radial table. -/
private theorem pderiv_vGamma_r_v (hr : x 1 ≠ 0) (c d : Fin 4) :
    pderiv 1 (fun y => vGamma m m₁ y 0 c d) x = vDGammaR m m₁ x 0 c d := by
  fin_cases c <;> fin_cases d <;>
    simp only [vGamma, vDGammaR, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        (hasDerivAt_vConstDivSq (m (x 0)) hr)
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) ((hasDerivAt_id' (x 1)).neg)
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        (((hasDerivAt_id' (x 1)).mul_const (Real.sin (x 2) ^ 2)).neg.congr_deriv (by ring1))

/-- `∂_r Γ^r_{cd}` — the `a = r` block of the radial table.  This is the only block that
touches `m′`, through `Γ^r_{vv} = m′/r + m/r² − 2m²/r³`, which is deliberately stored as
three `constant / rᵏ` terms so that its radial derivative is a three-term combinator chain
rather than a quotient rule on `(r²m′ + (r − 2m)m)/r³`. -/
private theorem pderiv_vGamma_r_r (hr : x 1 ≠ 0) (c d : Fin 4) :
    pderiv 1 (fun y => vGamma m m₁ y 1 c d) x = vDGammaR m m₁ x 1 c d := by
  fin_cases c <;> fin_cases d <;>
    simp only [vGamma, vDGammaR, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        ((((hasDerivAt_vConstDiv (m₁ (x 0)) hr).fun_add
            (hasDerivAt_vConstDivSq (m (x 0)) hr)).fun_sub
            (hasDerivAt_vConstDivCube (2 * m (x 0) ^ 2) hr)).congr_deriv (by ring1))
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        ((hasDerivAt_vConstDivSq (m (x 0)) hr).neg.congr_deriv (by ring1))
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        ((hasDerivAt_id' (x 1)).neg.add_const (2 * m (x 0)))
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        ((((hasDerivAt_id' (x 1)).neg.add_const (2 * m (x 0))).mul_const
            (Real.sin (x 2) ^ 2)).congr_deriv (by ring1))

/-- `∂_r Γ^θ_{cd}` — the `a = θ` block of the radial table. -/
private theorem pderiv_vGamma_r_th (hr : x 1 ≠ 0) (c d : Fin 4) :
    pderiv 1 (fun y => vGamma m m₁ y 2 c d) x = vDGammaR m m₁ x 2 c d := by
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  fin_cases c <;> fin_cases d <;>
    simp only [vGamma, vDGammaR, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hasDerivAt_vOneDivR hr)
    | exact pderiv_of_ne h21 (fun s => -(Real.sin s * Real.cos s)) x

/-- `∂_r Γ^φ_{cd}` — the `a = φ` block of the radial table. -/
private theorem pderiv_vGamma_r_ph (hr : x 1 ≠ 0) (c d : Fin 4) :
    pderiv 1 (fun y => vGamma m m₁ y 3 c d) x = vDGammaR m m₁ x 3 c d := by
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  fin_cases c <;> fin_cases d <;>
    simp only [vGamma, vDGammaR, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hasDerivAt_vOneDivR hr)
    | exact pderiv_of_ne h21 (fun s => Real.cos s / Real.sin s) x

end DGammaR

/-- **`∂_r Γ^a_{cd}`**, all 64 components. -/
theorem pderiv_vGamma_r {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) (a c d : Fin 4) :
    pderiv 1 (fun y => vGamma m m₁ y a c d) x = vDGammaR m m₁ x a c d := by
  fin_cases a
  · exact pderiv_vGamma_r_v hr c d
  · exact pderiv_vGamma_r_r hr c d
  · exact pderiv_vGamma_r_th hr c d
  · exact pderiv_vGamma_r_ph hr c d

/-- **`∂_θ Γ^a_{cd}`**, all 64 components at once. -/
theorem pderiv_vGamma_th {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ} (hs : Real.sin (x 2) ≠ 0)
    (a c d : Fin 4) :
    pderiv 2 (fun y => vGamma m m₁ y a c d) x = vDGammaT m x a c d := by
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
    simp only [vGamma, vDGammaT, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hasDerivAt_vNegSinCos (x 2))
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hasDerivAt_vCot hs)
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        (hasDerivAt_vNegConstMulSinSq (x 1) (x 2))
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp)
        (hasDerivAt_vConstMulSinSq (-(x 1) + 2 * m (x 0)) (x 2))
    | exact v_pderiv_of_const (fun _ => by simp)

end GRLab
