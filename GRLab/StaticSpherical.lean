/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.Curvature

/-!
# The static spherically symmetric chart

Coordinates are `x 0 = t`, `x 1 = r`, `x 2 = θ`, `x 3 = φ`, and the metric is

  `ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`,

the general static spherically symmetric line element in "areal radius" gauge.  Every
vacuum-type spherical solution used in the junction-condition literature is of this form
(`f = 1 − 2M/r` Schwarzschild, `f = 1 − 2M/r + Q²/r²` Reissner–Nordström,
`f = 1 − 2M/r − Λr²/3` Schwarzschild–de Sitter, `f = 1 − 2M/r − c/r^{3w+1}` Kiselev).

Working with a general lapse `f` rather than a specific rational function is a deliberate
tractability choice: `ring` and `field_simp` see `f (x 1)`, `f₁ (x 1)`, `f₂ (x 1)` as
*atoms*, so the curvature computation never blows up into rational-function normalisation.
Specialisation to a particular solution is then pure scalar algebra with no calculus.
-/

namespace GRLab

open Matrix Filter Topology

/-- The general static spherically symmetric metric with lapse `f`:
`diag(−f(r), 1/f(r), r², r² sin²θ)` in coordinates `(t, r, θ, φ)`. -/
noncomputable def ssMetric (f : ℝ → ℝ) : MetricFn 4 := fun x =>
  Matrix.diagonal ![-(f (x 1)), (f (x 1))⁻¹, (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

lemma ssMetric_apply (f : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ssMetric f x i j =
      if i = j then ![-(f (x 1)), (f (x 1))⁻¹, (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2] i
      else 0 := by
  simp [ssMetric, Matrix.diagonal_apply]

/-- A diagonal metric is symmetric. -/
theorem ssMetric_isSymm (f : ℝ → ℝ) : IsSymmetricMetric (ssMetric f) := by
  intro y i j
  rcases eq_or_ne i j with h | h
  · rw [h]
  · rw [ssMetric_apply, ssMetric_apply, if_neg h, if_neg h.symm]

/-- The inverse metric `diag(−1/f, f, 1/r², 1/(r² sin²θ))`. -/
theorem ssMetric_inv {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    (ssMetric f x)⁻¹ = Matrix.diagonal
      ![-(f (x 1))⁻¹, f (x 1), ((x 1) ^ 2)⁻¹, ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [ssMetric, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

/-- The determinant of the static spherical metric is `−r⁴ sin²θ`. -/
theorem ssMetric_det {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hf : f (x 1) ≠ 0) :
    (ssMetric f x).det = -((x 1) ^ 4 * Real.sin (x 2) ^ 2) := by
  rw [ssMetric, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  field_simp

theorem ssMetric_isUnit_det {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : IsUnit (ssMetric f x).det := by
  rw [ssMetric_det hf]
  refine isUnit_iff_ne_zero.mpr ?_
  simp only [ne_eq, neg_eq_zero, mul_eq_zero]
  push Not
  exact ⟨by simpa using hr, by simpa using hs⟩

/-- **The Christoffel table** for the static spherically symmetric chart, indexed
`ssGamma f f₁ x a b c = Γ^a_{bc}`, where `f₁` is the derivative of `f`.

Nonzero entries (all others are zero), verified against an independent sympy computation
and against a separate computer-algebra curvature engine:

| symbol | value |
|---|---|
| `Γ^t_{tr} = Γ^t_{rt}` | `f′/(2f)` |
| `Γ^r_{tt}` | `f f′/2` |
| `Γ^r_{rr}` | `−f′/(2f)` |
| `Γ^r_{θθ}` | `−r f` |
| `Γ^r_{φφ}` | `−r f sin²θ` |
| `Γ^θ_{rθ} = Γ^θ_{θr}` | `1/r` |
| `Γ^θ_{φφ}` | `−sinθ cosθ` |
| `Γ^φ_{rφ} = Γ^φ_{φr}` | `1/r` |
| `Γ^φ_{θφ} = Γ^φ_{φθ}` | `cosθ/sinθ` |
-/
noncomputable def ssGamma (f f₁ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ -- a = 0  (t)
     ![![0, f₁ (x 1) / (2 * f (x 1)), 0, 0],
       ![f₁ (x 1) / (2 * f (x 1)), 0, 0, 0],
       ![0, 0, 0, 0],
       ![0, 0, 0, 0]],
     -- a = 1  (r)
     ![![f (x 1) * f₁ (x 1) / 2, 0, 0, 0],
       ![0, -(f₁ (x 1) / (2 * f (x 1))), 0, 0],
       ![0, 0, -(x 1 * f (x 1)), 0],
       ![0, 0, 0, -(x 1 * f (x 1) * Real.sin (x 2) ^ 2)]],
     -- a = 2  (θ)
     ![![0, 0, 0, 0],
       ![0, 0, 1 / x 1, 0],
       ![0, 1 / x 1, 0, 0],
       ![0, 0, 0, -(Real.sin (x 2) * Real.cos (x 2))]],
     -- a = 3  (φ)
     ![![0, 0, 0, 0],
       ![0, 0, 0, 1 / x 1],
       ![0, 0, 0, Real.cos (x 2) / Real.sin (x 2)],
       ![0, 1 / x 1, Real.cos (x 2) / Real.sin (x 2), 0]]]

/-! ## Metric partial derivatives

The `ssMetric` is a *total* function given by a closed formula, so every coordinate section
of every component is a globally defined one-variable function.  That means the global form
`pderiv_eq_of_hasDerivAt'` applies — no neighbourhood bookkeeping is needed here, and the
only analytic hypothesis is `HasDerivAt f (f₁ (x 1)) (x 1)` (plus `f (x 1) ≠ 0` for the
`g_{rr}` section, which is `1/f`).
-/

/-- Table of metric partial derivatives, indexed `ssDMetric f f₁ x b d c = ∂_b g_{dc}`.

The nonzero entries are `∂_r g_{tt} = −f′`, `∂_r g_{rr} = −f′/f²`, `∂_r g_{θθ} = 2r`,
`∂_r g_{φφ} = 2r sin²θ` and `∂_θ g_{φφ} = 2r² sinθ cosθ`. -/
noncomputable def ssDMetric (f f₁ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
     ![![-(f₁ (x 1)), 0, 0, 0],
       ![0, -(f₁ (x 1) / (f (x 1))^2), 0, 0],
       ![0, 0, 2 * x 1, 0],
       ![0, 0, 0, 2 * x 1 * Real.sin (x 2)^2]],
     ![![0,0,0,0],![0,0,0,0],![0,0,0,0],
       ![0, 0, 0, 2 * (x 1)^2 * Real.sin (x 2) * Real.cos (x 2)]],
     ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]]

section Sections

variable {f f₁ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- A section that is constant along the `b`-th coordinate line has vanishing `b`-partial. -/
private lemma ss_pderiv_of_const {b : Fin 4} {F : (Fin 4 → ℝ) → ℝ}
    (h : ∀ t, F (coordLine x b t) = F x) : pderiv b F x = 0 :=
  pderiv_eq_of_hasDerivAt' h (hasDerivAt_const (x b) (F x))

/-! The sixteen sections of the four diagonal components.  `g_{tt} = −f(r)`,
`g_{rr} = f(r)⁻¹` and `g_{θθ} = r²` depend on `r` alone; `g_{φφ} = r² sin²θ` depends on
`r` and `θ`. -/

private lemma ss_dtt_0 : pderiv 0 (fun y => -f (y 1)) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_dtt_2 : pderiv 2 (fun y => -f (y 1)) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_dtt_3 : pderiv 3 (fun y => -f (y 1)) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)

private lemma ss_drr_0 : pderiv 0 (fun y => (f (y 1))⁻¹) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_drr_2 : pderiv 2 (fun y => (f (y 1))⁻¹) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_drr_3 : pderiv 3 (fun y => (f (y 1))⁻¹) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)

private lemma ss_dhh_0 : pderiv 0 (fun y => y 1 ^ 2) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_dhh_2 : pderiv 2 (fun y => y 1 ^ 2) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_dhh_3 : pderiv 3 (fun y => y 1 ^ 2) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)

private lemma ss_dpp_0 : pderiv 0 (fun y => y 1 ^ 2 * Real.sin (y 2) ^ 2) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)
private lemma ss_dpp_3 : pderiv 3 (fun y => y 1 ^ 2 * Real.sin (y 2) ^ 2) x = 0 :=
  ss_pderiv_of_const (fun _ => by simp)

/-- `∂_r g_{tt} = −f′(r)`. -/
private lemma ss_dtt_1 (hd : HasDerivAt f (f₁ (x 1)) (x 1)) :
    pderiv 1 (fun y => -f (y 1)) x = -f₁ (x 1) :=
  pderiv_eq_of_hasDerivAt' (φ := fun t => -f t) (fun _ => by simp) hd.neg

/-- `∂_r g_{rr} = −f′(r)/f(r)²`. -/
private lemma ss_drr_1 (hd : HasDerivAt f (f₁ (x 1)) (x 1)) (hf : f (x 1) ≠ 0) :
    pderiv 1 (fun y => (f (y 1))⁻¹) x = -(f₁ (x 1) / f (x 1) ^ 2) := by
  have h := hd.fun_inv hf
  rw [neg_div] at h
  exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) h

/-- `∂_r g_{θθ} = 2r`. -/
private lemma ss_dhh_1 : pderiv 1 (fun y => y 1 ^ 2) x = 2 * x 1 := by
  refine pderiv_eq_of_hasDerivAt' (φ := fun t => t ^ 2) (fun _ => by simp) ?_
  simpa using hasDerivAt_pow 2 (x 1)

/-- `∂_r g_{φφ} = 2r sin²θ`. -/
private lemma ss_dpp_1 :
    pderiv 1 (fun y => y 1 ^ 2 * Real.sin (y 2) ^ 2) x = 2 * x 1 * Real.sin (x 2) ^ 2 := by
  refine pderiv_eq_of_hasDerivAt'
    (φ := fun t => t ^ 2 * Real.sin (x 2) ^ 2) (fun _ => by simp) ?_
  simpa using (hasDerivAt_pow 2 (x 1)).mul_const (Real.sin (x 2) ^ 2)

/-- `∂_θ g_{φφ} = 2r² sinθ cosθ`. -/
private lemma ss_dpp_2 : pderiv 2 (fun y => y 1 ^ 2 * Real.sin (y 2) ^ 2) x
    = 2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2) := by
  refine pderiv_eq_of_hasDerivAt'
    (φ := fun t => x 1 ^ 2 * Real.sin t ^ 2) (fun _ => by simp) ?_
  refine (((Real.hasDerivAt_sin (x 2)).fun_pow 2).const_mul (x 1 ^ 2)).congr_deriv ?_
  push_cast
  ring

end Sections

/-- **All sixty-four first partial derivatives of the static spherical metric.**
`∂_b g_{dc} = ssDMetric f f₁ x b d c`, for any `f` differentiable at the areal radius
`r = x 1` with derivative `f₁ r`, and nonvanishing there. -/
theorem pderiv_ssMetric {f f₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt f (f₁ (x 1)) (x 1)) (hf : f (x 1) ≠ 0) (b d c : Fin 4) :
    pderiv b (fun y => ssMetric f y d c) x = ssDMetric f f₁ x b d c := by
  fin_cases b <;> fin_cases d <;> fin_cases c <;>
    simp only [ssDMetric, ssMetric_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      reduceIte, Fin.reduceEq, if_false, pderiv_const,
      ss_dtt_0, ss_dtt_1 hd, ss_dtt_2, ss_dtt_3,
      ss_drr_0, ss_drr_1 hd hf, ss_drr_2, ss_drr_3,
      ss_dhh_0, ss_dhh_1, ss_dhh_2, ss_dhh_3,
      ss_dpp_0, ss_dpp_1, ss_dpp_2, ss_dpp_3]

/-- **The Christoffel symbols of the static spherically symmetric metric.**

`christoffel (ssMetric f) x = ssGamma f f₁ x` on the region where `f(r) ≠ 0`, `r ≠ 0` and
`sin θ ≠ 0`, i.e. away from the horizon, the centre and the polar axis — exactly the domain
on which the areal-radius chart is a chart.  The only analytic input is one `HasDerivAt`
fact about the lapse; everything else is finite linear algebra over `Fin 4`. -/
theorem christoffel_ss {f f₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt f (f₁ (x 1)) (x 1)) (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (a b c : Fin 4) :
    christoffel (ssMetric f) x a b c = ssGamma f f₁ x a b c := by
  unfold christoffel
  rw [ssMetric_inv hf hr hs]
  simp only [Fin.sum_univ_four, pderiv_ssMetric hd hf, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [ssGamma, ssDMetric, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false] <;>
    field_simp <;>
    ring

end GRLab
