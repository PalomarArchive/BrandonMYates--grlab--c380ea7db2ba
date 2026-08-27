/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.StaticSpherical

/-!
# Ricci curvature of the static spherically symmetric chart

The flagship computation.  For `ds² = −f dt² + f⁻¹dr² + r²dθ² + r²sin²θ dφ²` the Ricci
tensor is diagonal for **every** lapse `f`, with (writing `E₁ = f″/2 + f′/r`)

  `R_tt = f · E₁`,  `R_rr = −E₁/f`,  `R_θθ = 1 − f − r f′`,  `R_φφ = sin²θ · R_θθ`.

Every value here was fixed by an independent sympy computation cross-checked against
a separate computer-algebra curvature engine *before* any Lean proof was attempted; see `README.md`.
-/

namespace GRLab

open Matrix Filter Topology

/-! ### Neighbourhood plumbing

Differentiating a Christoffel symbol needs the Christoffel *table* to be valid on a whole
neighbourhood, not just at the point, because the metric is only nondegenerate on the open
set `{r ≠ 0, f(r) ≠ 0, sinθ ≠ 0}`.  These lemmas move between the two.
-/

/-- Two functions agreeing on a set that the coordinate line eventually lies in have the
same partial derivative at the point. -/
lemma pderiv_congr_of_mem {n : ℕ} {b : Fin n} {F G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : ∀ᶠ t in 𝓝 (x b), coordLine x b t ∈ U)
    (hFG : ∀ y ∈ U, F y = G y) : pderiv b F x = pderiv b G x :=
  pderiv_congr (hU.mono fun _ ht => hFG _ ht)

/-- The open region on which the static spherical chart is a genuine Lorentzian metric and
the Christoffel table is valid. -/
def ssGood (f f₁ : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {y | y 1 ≠ 0 ∧ f (y 1) ≠ 0 ∧ Real.sin (y 2) ≠ 0 ∧ HasDerivAt f (f₁ (y 1)) (y 1)}

variable {f f₁ f₂ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- Along the `t` (`b = 0`) and `φ` (`b = 3`) directions nothing that `ssGood` constrains
moves, so the good set is entered trivially. -/
lemma eventually_ssGood_const (b : Fin 4) (h1 : (1 : Fin 4) ≠ b) (h2 : (2 : Fin 4) ≠ b)
    (hx : x ∈ ssGood f f₁) : ∀ᶠ t in 𝓝 (x b), coordLine x b t ∈ ssGood f f₁ := by
  filter_upwards with _
  simpa only [ssGood, Set.mem_setOf_eq, coordLine_of_ne h1, coordLine_of_ne h2] using hx

/-- Along the radial direction. -/
lemma eventually_ssGood_radial
    (hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt f (f₁ s) s) (hF : ∀ᶠ s in 𝓝 (x 1), f s ≠ 0)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0) (hS : Real.sin (x 2) ≠ 0) :
    ∀ᶠ t in 𝓝 (x 1), coordLine x 1 t ∈ ssGood f f₁ := by
  filter_upwards [hD, hF, hR] with t ht1 ht2 ht3
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [coordLine_same, coordLine_of_ne (show (2 : Fin 4) ≠ 1 by decide)]
  · exact ht3
  · exact ht2
  · exact hS
  · exact ht1

/-- Along the polar direction. -/
lemma eventually_ssGood_polar (hx : x ∈ ssGood f f₁) :
    ∀ᶠ t in 𝓝 (x 2), coordLine x 2 t ∈ ssGood f f₁ := by
  have hsin : ∀ᶠ t in 𝓝 (x 2), Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hx.2.2.1
  filter_upwards [hsin] with t ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [coordLine_same, coordLine_of_ne (show (1 : Fin 4) ≠ 2 by decide)]
  · exact hx.1
  · exact hx.2.1
  · exact ht
  · exact hx.2.2.2

/-! ### Derivatives of the Christoffel table

`ssGamma f f₁ y a c d` depends on `y` only through `y 1 = r` and `y 2 = θ`, so the `t` and
`φ` partials vanish identically and only two tables are needed.  All 26 entries below were
verified against an independent `sympy` computation, 26/26 agreeing.
-/

/-- `∂_r Γ^a_{cd}`, indexed `[a][c][d]`. -/
noncomputable def ssDGammaR (f f₁ f₂ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ -- a = 0  (t)
     ![![0, (f₂ (x 1) * f (x 1) - f₁ (x 1) ^ 2) / (2 * f (x 1) ^ 2), 0, 0],
       ![(f₂ (x 1) * f (x 1) - f₁ (x 1) ^ 2) / (2 * f (x 1) ^ 2), 0, 0, 0],
       ![0, 0, 0, 0],
       ![0, 0, 0, 0]],
     -- a = 1  (r)
     ![![(f₁ (x 1) ^ 2 + f (x 1) * f₂ (x 1)) / 2, 0, 0, 0],
       ![0, -((f₂ (x 1) * f (x 1) - f₁ (x 1) ^ 2) / (2 * f (x 1) ^ 2)), 0, 0],
       ![0, 0, -(f (x 1) + x 1 * f₁ (x 1)), 0],
       ![0, 0, 0, -((f (x 1) + x 1 * f₁ (x 1)) * Real.sin (x 2) ^ 2)]],
     -- a = 2  (θ)
     ![![0, 0, 0, 0],
       ![0, 0, -(1 / (x 1) ^ 2), 0],
       ![0, -(1 / (x 1) ^ 2), 0, 0],
       ![0, 0, 0, 0]],
     -- a = 3  (φ)
     ![![0, 0, 0, 0],
       ![0, 0, 0, -(1 / (x 1) ^ 2)],
       ![0, 0, 0, 0],
       ![0, -(1 / (x 1) ^ 2), 0, 0]]]

/-- `∂_θ Γ^a_{cd}`, indexed `[a][c][d]`. -/
noncomputable def ssDGammaT (f _f₁ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ -- a = 0  (t)
     ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
     -- a = 1  (r)
     ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
       ![0, 0, 0, -(2 * x 1 * f (x 1) * Real.sin (x 2) * Real.cos (x 2))]],
     -- a = 2  (θ)
     ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
       ![0, 0, 0, Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2]],
     -- a = 3  (φ)
     ![![0, 0, 0, 0],
       ![0, 0, 0, 0],
       ![0, 0, 0, -(1 / Real.sin (x 2) ^ 2)],
       ![0, 0, -(1 / Real.sin (x 2) ^ 2), 0]]]

/-- **The Ricci tensor of the static spherically symmetric chart**, indexed `[b][d]`.
Diagonal for every lapse `f`.  With `E₁ = f″/2 + f′/r`:
`R_tt = f E₁`, `R_rr = −E₁/f`, `R_θθ = 1 − f − r f′`, `R_φφ = sin²θ R_θθ`. -/
noncomputable def ssRicci (f f₁ f₂ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![f (x 1) * (f₂ (x 1) / 2 + f₁ (x 1) / x 1), 0, 0, 0],
    ![0, -((f₂ (x 1) / 2 + f₁ (x 1) / x 1) / f (x 1)), 0, 0],
    ![0, 0, 1 - f (x 1) - x 1 * f₁ (x 1), 0],
    ![0, 0, 0, (1 - f (x 1) - x 1 * f₁ (x 1)) * Real.sin (x 2) ^ 2]]

/-! ### The four partial-derivative theorems for the Christoffel table

`ssGamma` reads `x` only through `x 1 = r` and `x 2 = θ`, so `∂_t Γ = ∂_φ Γ = 0`
identically, while `∂_r Γ` and `∂_θ Γ` are the two tables above.  The `HasDerivAt`
helpers isolate the six one-variable shapes that occur, which keeps the 64-way index
split cheap.
-/

/-- Along a direction that moves neither `r` nor `θ`, the whole Christoffel table is
constant. -/
lemma ssGamma_coordLine_of_ne (f f₁ : ℝ → ℝ) (x : Fin 4 → ℝ) (b : Fin 4)
    (h1 : (1 : Fin 4) ≠ b) (h2 : (2 : Fin 4) ≠ b) (t : ℝ) :
    ssGamma f f₁ (coordLine x b t) = ssGamma f f₁ x := by
  simp only [ssGamma, coordLine_of_ne h1, coordLine_of_ne h2]

/-- **The chart is static**: no Christoffel symbol depends on `t`. -/
theorem pderiv_ssGamma_t (f f₁ : ℝ → ℝ) (x : Fin 4 → ℝ) (a c d : Fin 4) :
    pderiv 0 (fun y => ssGamma f f₁ y a c d) x = 0 :=
  pderiv_eq_of_hasDerivAt' (φ := fun _ => ssGamma f f₁ x a c d)
    (fun t => by rw [ssGamma_coordLine_of_ne f f₁ x 0 (by decide) (by decide) t])
    (hasDerivAt_const _ _)

/-- **The chart is axisymmetric**: no Christoffel symbol depends on `φ`. -/
theorem pderiv_ssGamma_phi (f f₁ : ℝ → ℝ) (x : Fin 4 → ℝ) (a c d : Fin 4) :
    pderiv 3 (fun y => ssGamma f f₁ y a c d) x = 0 :=
  pderiv_eq_of_hasDerivAt' (φ := fun _ => ssGamma f f₁ x a c d)
    (fun t => by rw [ssGamma_coordLine_of_ne f f₁ x 3 (by decide) (by decide) t])
    (hasDerivAt_const _ _)

/-! #### One-variable derivative shapes -/

/-- `d/dr (f′/(2f)) = (f″f − f′²)/(2f²)`. -/
private lemma hasDerivAt_lapseRatio (hd1 : HasDerivAt f (f₁ (x 1)) (x 1))
    (hd2 : HasDerivAt f₁ (f₂ (x 1)) (x 1)) (hf : f (x 1) ≠ 0) :
    HasDerivAt (fun t => f₁ t / (2 * f t))
      ((f₂ (x 1) * f (x 1) - f₁ (x 1) ^ 2) / (2 * f (x 1) ^ 2)) (x 1) :=
  (hd2.fun_div (hd1.const_mul 2) (mul_ne_zero two_ne_zero hf)).congr_deriv (by field_simp)

/-- `d/dr (f f′/2) = (f′² + f f″)/2`. -/
private lemma hasDerivAt_lapseProd (hd1 : HasDerivAt f (f₁ (x 1)) (x 1))
    (hd2 : HasDerivAt f₁ (f₂ (x 1)) (x 1)) :
    HasDerivAt (fun t => f t * f₁ t / 2)
      ((f₁ (x 1) ^ 2 + f (x 1) * f₂ (x 1)) / 2) (x 1) :=
  ((hd1.fun_mul hd2).div_const 2).congr_deriv (by ring)

/-- `d/dr (r f) = f + r f′`. -/
private lemma hasDerivAt_rMulLapse (hd1 : HasDerivAt f (f₁ (x 1)) (x 1)) :
    HasDerivAt (fun t => t * f t) (f (x 1) + x 1 * f₁ (x 1)) (x 1) :=
  ((hasDerivAt_id' (x 1)).fun_mul hd1).congr_deriv (by ring)

/-- `d/dr (1/r) = −1/r²`. -/
private lemma hasDerivAt_oneDivR (hr : x 1 ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / t) (-(1 / (x 1) ^ 2)) (x 1) :=
  ((hasDerivAt_const (x 1) (1 : ℝ)).fun_div (hasDerivAt_id' (x 1)) hr).congr_deriv (by
    field_simp; ring)

/-- `d/dθ (−sinθ cosθ) = sin²θ − cos²θ`. -/
private lemma hasDerivAt_negSinCos (y : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.sin t * Real.cos t))
      (Real.sin y ^ 2 - Real.cos y ^ 2) y :=
  (((Real.hasDerivAt_sin y).fun_mul (Real.hasDerivAt_cos y)).fun_neg).congr_deriv (by ring)

/-- `d/dθ (cosθ/sinθ) = −1/sin²θ`. -/
private lemma hasDerivAt_cot {y : ℝ} (hs : Real.sin y ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin y ^ 2)) y :=
  ((Real.hasDerivAt_cos y).fun_div (Real.hasDerivAt_sin y) hs).congr_deriv (by
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq y])

/-- `d/dθ (−r f sin²θ) = −2 r f sinθ cosθ`. -/
private lemma hasDerivAt_negLapseSinSq (r fr y : ℝ) :
    HasDerivAt (fun t : ℝ => -(r * fr * Real.sin t ^ 2))
      (-(2 * r * fr * Real.sin y * Real.cos y)) y :=
  ((((Real.hasDerivAt_sin y).fun_pow 2).const_mul (r * fr)).fun_neg).congr_deriv (by
    push_cast; ring)

/-! #### The radial and polar tables -/

/-- **`∂_r Γ^a_{cd} = ssDGammaR`**, all 64 components at once. -/
theorem pderiv_ssGamma_r (hd1 : HasDerivAt f (f₁ (x 1)) (x 1))
    (hd2 : HasDerivAt f₁ (f₂ (x 1)) (x 1)) (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0) (a c d : Fin 4) :
    pderiv 1 (fun y => ssGamma f f₁ y a c d) x = ssDGammaR f f₁ f₂ x a c d := by
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
    simp only [ssGamma, ssDGammaR, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp) (hasDerivAt_lapseRatio hd1 hd2 hf)
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp)
        ((hasDerivAt_lapseRatio hd1 hd2 hf).fun_neg)
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp) (hasDerivAt_lapseProd hd1 hd2)
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp) ((hasDerivAt_rMulLapse hd1).fun_neg)
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp)
        (((hasDerivAt_rMulLapse hd1).mul_const (Real.sin (x 2) ^ 2)).fun_neg)
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp) (hasDerivAt_oneDivR hr)
    | exact pderiv_of_ne h21 (fun s => -(Real.sin s * Real.cos s)) x
    | exact pderiv_of_ne h21 (fun s => Real.cos s / Real.sin s) x

/-- **`∂_θ Γ^a_{cd} = ssDGammaT`**, all 64 components at once. -/
theorem pderiv_ssGamma_th (hs : Real.sin (x 2) ≠ 0) (a c d : Fin 4) :
    pderiv 2 (fun y => ssGamma f f₁ y a c d) x = ssDGammaT f f₁ x a c d := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
    simp only [ssGamma, ssDGammaT, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp) (hasDerivAt_negSinCos (x 2))
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp) (hasDerivAt_cot hs)
    | exact pderiv_eq_of_hasDerivAt' (fun t => by simp)
        (hasDerivAt_negLapseSinSq (x 1) (f (x 1)) (x 2))
    | exact pderiv_of_ne h12 (fun s => -(f₁ s / (2 * f s))) x
    | exact pderiv_of_ne h12 (fun s => -(s * f s)) x
    | exact pderiv_of_ne h12 (fun s => 1 / s) x
    | exact pderiv_of_ne h12 (fun s => f s * f₁ s / 2) x
    | exact pderiv_of_ne h12 (fun s => f₁ s / (2 * f s)) x


/-! ### The sixteen Ricci components

Each component is its own declaration.  That is not cosmetic: proving all sixteen inside a
single `fin_cases b <;> fin_cases d <;> …` chain makes them share one heartbeat budget and
times out even at `maxHeartbeats 2000000`, whereas as separate declarations the whole set
elaborates in under 15 seconds.  See the trap notes in `README.md`.
-/

section Components
variable {f f₁ f₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
  (hp0 : ∀ a c d, pderiv 0 (fun y => ssGamma f f₁ y a c d) x = 0)
  (hp3 : ∀ a c d, pderiv 3 (fun y => ssGamma f f₁ y a c d) x = 0)
  (hpr : ∀ a c d, pderiv 1 (fun y => ssGamma f f₁ y a c d) x = ssDGammaR f f₁ f₂ x a c d)
  (hpt : ∀ a c d, pderiv 2 (fun y => ssGamma f f₁ y a c d) x = ssDGammaT f f₁ x a c d)
  (hg  : ∀ a c d, christoffel (ssMetric f) x a c d = ssGamma f f₁ x a c d)
  (hb  : ∀ (c a e g : Fin 4), pderiv c (fun y => christoffel (ssMetric f) y a e g) x
          = pderiv c (fun y => ssGamma f f₁ y a e g) x)
  (hr0 : x 1 ≠ 0) (hf0 : f (x 1) ≠ 0) (hs0 : Real.sin (x 2) ≠ 0)

include hp0 hp3 hpr hpt hg hb hr0 hf0 hs0

private theorem ricci_ss_00 : ricci (ssMetric f) x 0 0 = ssRicci f f₁ f₂ x 0 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_01 : ricci (ssMetric f) x 0 1 = ssRicci f f₁ f₂ x 0 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_02 : ricci (ssMetric f) x 0 2 = ssRicci f f₁ f₂ x 0 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_03 : ricci (ssMetric f) x 0 3 = ssRicci f f₁ f₂ x 0 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_10 : ricci (ssMetric f) x 1 0 = ssRicci f f₁ f₂ x 1 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_11 : ricci (ssMetric f) x 1 1 = ssRicci f f₁ f₂ x 1 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_12 : ricci (ssMetric f) x 1 2 = ssRicci f f₁ f₂ x 1 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_13 : ricci (ssMetric f) x 1 3 = ssRicci f f₁ f₂ x 1 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_20 : ricci (ssMetric f) x 2 0 = ssRicci f f₁ f₂ x 2 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_21 : ricci (ssMetric f) x 2 1 = ssRicci f f₁ f₂ x 2 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_22 : ricci (ssMetric f) x 2 2 = ssRicci f f₁ f₂ x 2 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  simp only [Real.cos_sq']
  ring

private theorem ricci_ss_23 : ricci (ssMetric f) x 2 3 = ssRicci f f₁ f₂ x 2 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_30 : ricci (ssMetric f) x 3 0 = ssRicci f f₁ f₂ x 3 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_31 : ricci (ssMetric f) x 3 1 = ssRicci f f₁ f₂ x 3 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_32 : ricci (ssMetric f) x 3 2 = ssRicci f f₁ f₂ x 3 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_ss_33 : ricci (ssMetric f) x 3 3 = ssRicci f f₁ f₂ x 3 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp0, hp3, hpr, hpt, hg]
  simp only [ssGamma, ssDGammaR, ssDGammaT, ssRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  simp only [Real.cos_sq']
  ring

end Components

/-! ### The Ricci tensor of the static spherically symmetric chart -/

/-- **The Ricci tensor for an arbitrary lapse.**  With `f₁ = f′` on a neighbourhood of `r`,
`f₂ (r) = f″(r)`, and the chart nondegenerate near `r` (`f ≠ 0`, `r ≠ 0`, `sinθ ≠ 0`):

  `R_tt = f (f″/2 + f′/r)`,   `R_rr = −(f″/2 + f′/r)/f`,
  `R_θθ = 1 − f − r f′`,      `R_φφ = sin²θ (1 − f − r f′)`,

and every off-diagonal component vanishes. -/
theorem ricci_ss {f f₁ f₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt f (f₁ s) s)
    (hF : ∀ᶠ s in 𝓝 (x 1), f s ≠ 0)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hd2 : HasDerivAt f₁ (f₂ (x 1)) (x 1))
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    ricci (ssMetric f) x b d = ssRicci f f₁ f₂ x b d := by
  have hx : x ∈ ssGood f f₁ := ⟨hR.self_of_nhds, hF.self_of_nhds, hs, hD.self_of_nhds⟩
  have hr0 : x 1 ≠ 0 := hx.1
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  have hg : ∀ a c d, christoffel (ssMetric f) x a c d = ssGamma f f₁ x a c d :=
    fun a c d => christoffel_ss hx.2.2.2 hf0 hr0 hs a c d
  have hb : ∀ (c a e g : Fin 4), pderiv c (fun y => christoffel (ssMetric f) y a e g) x
      = pderiv c (fun y => ssGamma f f₁ y a e g) x := by
    intro c a e g
    fin_cases c
    · exact pderiv_congr_of_mem (eventually_ssGood_const 0 (by decide) (by decide) hx)
        (fun y hy => christoffel_ss hy.2.2.2 hy.2.1 hy.1 hy.2.2.1 a e g)
    · exact pderiv_congr_of_mem (eventually_ssGood_radial hD hF hR hs)
        (fun y hy => christoffel_ss hy.2.2.2 hy.2.1 hy.1 hy.2.2.1 a e g)
    · exact pderiv_congr_of_mem (eventually_ssGood_polar hx)
        (fun y hy => christoffel_ss hy.2.2.2 hy.2.1 hy.1 hy.2.2.1 a e g)
    · exact pderiv_congr_of_mem (eventually_ssGood_const 3 (by decide) (by decide) hx)
        (fun y hy => christoffel_ss hy.2.2.2 hy.2.1 hy.1 hy.2.2.1 a e g)
  have hp0 := pderiv_ssGamma_t f f₁ x
  have hp3 := pderiv_ssGamma_phi f f₁ x
  have hpr : ∀ a c d, pderiv 1 (fun y => ssGamma f f₁ y a c d) x = ssDGammaR f f₁ f₂ x a c d :=
    fun a c d => pderiv_ssGamma_r hx.2.2.2 hd2 hf0 hr0 a c d
  have hpt : ∀ a c d, pderiv 2 (fun y => ssGamma f f₁ y a c d) x = ssDGammaT f f₁ x a c d :=
    fun a c d => pderiv_ssGamma_th hs a c d
  fin_cases b <;> fin_cases d
  · exact ricci_ss_00 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_01 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_02 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_03 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_10 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_11 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_12 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_13 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_20 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_21 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_22 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_23 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_30 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_31 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_32 hp0 hp3 hpr hpt hg hb hr0 hf0 hs
  · exact ricci_ss_33 hp0 hp3 hpr hpt hg hb hr0 hf0 hs

/-- **Vacuum condition for a static spherically symmetric metric.**  The chart is Ricci-flat
at `x` exactly when the two scalar brackets vanish there. -/
theorem ricciFlatAt_ss_iff {f f₁ f₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt f (f₁ s) s)
    (hF : ∀ᶠ s in 𝓝 (x 1), f s ≠ 0)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hd2 : HasDerivAt f₁ (f₂ (x 1)) (x 1))
    (hs : Real.sin (x 2) ≠ 0) :
    RicciFlatAt (ssMetric f) x ↔
      (f₂ (x 1) / 2 + f₁ (x 1) / x 1 = 0 ∧ 1 - f (x 1) - x 1 * f₁ (x 1) = 0) := by
  have hr0 : x 1 ≠ 0 := hR.self_of_nhds
  have hf0 : f (x 1) ≠ 0 := hF.self_of_nhds
  constructor
  · intro h
    have h00 := h 0 0
    have h22 := h 2 2
    rw [ricci_ss hD hF hR hd2 hs] at h00 h22
    simp only [ssRicci, Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue] at h00 h22
    refine ⟨?_, h22⟩
    rcases mul_eq_zero.mp h00 with h' | h'
    · exact absurd h' hf0
    · exact h'
  · rintro ⟨hB, hA⟩ b d
    rw [ricci_ss hD hF hR hd2 hs]
    fin_cases b <;> fin_cases d <;>
      simp only [ssRicci, Fin.isValue] <;>
      simp [hA, hB]

end GRLab
