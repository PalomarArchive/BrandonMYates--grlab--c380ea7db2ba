/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.SSEinstein
import GRLab.Lapse

/-!
# Reissner–Nordström satisfies the Einstein equation with the defined Maxwell stress tensor

In coordinates `(t, r, θ, φ)` with signature `(−,+,+,+)` and `G = c = 1`,

  `ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`,   `f = 1 − 2M/r + Q²/r²`,

is the charged, static, spherically symmetric black hole.  Unlike Schwarzschild it is
**not** Ricci-flat — the Coulomb field carries energy — but its Ricci scalar still
vanishes, because the Maxwell stress tensor is traceless in four dimensions.  The two
scalar brackets of `GRLab/Lapse.lean` are

  `A = 1 − f − r f′ = Q²/r²`,   `B = f″/2 + f′/r = Q²/r⁴`,

so by `GRLab.ricci_ss` and `GRLab.scalarCurvature_ss`

  `R_tt = f Q²/r⁴`,  `R_rr = −Q²/(r⁴f)`,  `R_θθ = Q²/r²`,  `R_φφ = Q² sin²θ/r²`,
  `R = 2A/r² − 2B = 0`,   hence   `G_μν = R_μν`.

The matter side is the Faraday tensor of the Coulomb field, `F = (Q/r²) dt ∧ dr`, whose
Maxwell stress tensor `T_{μν} = (1/4π)(F_{μα}F_ν{}^α − ¼ g_{μν}F_{αβ}F^{αβ})` satisfies

  `F^{tr} = −Q/r²`,  `F_{αβ}F^{αβ} = −2Q²/r⁴`,
  `8π T_tt = Q²f/r⁴`, `8π T_rr = −Q²/(r⁴f)`, `8π T_θθ = Q²/r²`, `8π T_φφ = Q² sin²θ/r²`,

which is componentwise equal to `G_μν`.  That identity — `G_μν = 8π T_μν` in all sixteen
components — is `reissnerNordstrom_einstein_eq_maxwell`, the flagship of this module.

## Oracle

Every value above was fixed *before* any Lean proof was attempted, by an independent sympy
implementation of `GRLab`'s exact index formulas, cross-checked component-by-component
against a separate computer-algebra curvature engine: Christoffel 64/64 agree, Ricci
16/16 agree, Einstein 16/16 agree, scalar curvature agrees, and the residual
`G_μν − 8π T_μν` is exactly `0` in all sixteen components.  Zero mismatches.
-/

namespace GRLab

open Matrix Filter Topology

/-! ### The lapse -/

/-- The Reissner–Nordström lapse `f(r) = 1 − 2M/r + Q²/r²`. -/
noncomputable def rnF (M Q : ℝ) : ℝ → ℝ := fun s => 1 - 2 * M / s + Q ^ 2 / s ^ 2

/-- Its derivative, `f′(r) = 2M/r² − 2Q²/r³`. -/
noncomputable def rnF₁ (M Q : ℝ) : ℝ → ℝ := fun s => 2 * M / s ^ 2 - 2 * Q ^ 2 / s ^ 3

/-- Its second derivative, `f″(r) = −4M/r³ + 6Q²/r⁴`. -/
noncomputable def rnF₂ (M Q : ℝ) : ℝ → ℝ := fun s => -(4 * M / s ^ 3) + 6 * Q ^ 2 / s ^ 4

/-- The Reissner–Nordström metric. -/
noncomputable def reissnerNordstrom (M Q : ℝ) : MetricFn 4 := ssMetric (rnF M Q)

/-- The region where the chart is a chart: `r > 0`, off the horizons, off the poles. -/
def RNRegion (M Q : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-! ### The electromagnetic field -/

/-- Faraday tensor of the Coulomb field, `F = (Q/r²) dt ∧ dr`. -/
noncomputable def coulombF (Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, Q / (x 1) ^ 2, 0, 0], ![-(Q / (x 1) ^ 2), 0, 0, 0],
              ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def faradayUp (g : MetricFn 4) (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ μ α * (g x)⁻¹ ν β * F x α β

/-- The invariant `F_{αβ} F^{αβ}`. -/
noncomputable def faradayInvariant (g : MetricFn 4)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, F x α β * faradayUp g F x α β

/-- `F_{μα} F_ν{}^α = F_{μα} g^{αβ} F_{νβ}`. -/
noncomputable def faradayContract (g : MetricFn 4)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, F x μ α * (g x)⁻¹ α β * F x ν β

/-- **Maxwell stress-energy tensor**
`T_{μν} = (1/4π)(F_{μα}F_ν{}^α − ¼ g_{μν} F_{αβ}F^{αβ})`. -/
noncomputable def stressEM (g : MetricFn 4)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / (4 * Real.pi)) * (faradayContract g F x μ ν
    - (1 / 4 : ℝ) * g x μ ν * faradayInvariant g F x)

/-! ### Basic structure of the chart -/

/-- The Reissner–Nordström metric is diagonal, hence symmetric. -/
theorem reissnerNordstrom_isSymm (M Q : ℝ) : IsSymmetricMetric (reissnerNordstrom M Q) :=
  ssMetric_isSymm _

/-- The chart region is open in the radial direction. -/
theorem eventually_rnF_ne_zero {M Q r : ℝ} (hr : r ≠ 0) (h : rnF M Q r ≠ 0) :
    ∀ᶠ s in 𝓝 r, rnF M Q s ≠ 0 :=
  (hasDerivAt_rnLapse M Q hr).continuousAt.eventually_ne h

/-- Off the horizons, the centre and the poles the metric is nondegenerate. -/
theorem reissnerNordstrom_isUnit_det {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q) :
    IsUnit (reissnerNordstrom M Q x).det :=
  ssMetric_isUnit_det hx.2.1 (ne_of_gt hx.1) hx.2.2

/-! ### Curvature

Nothing here is a new curvature computation: `GRLab.ricci_ss` already did it for an
arbitrary lapse, and the specialisation is the pure scalar algebra of
`GRLab.rnLapse_areal` and `GRLab.rnLapse_radial`. -/

/-- The Ricci tensor of Reissner–Nordström. -/
theorem ricci_rn {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q) (b d : Fin 4) :
    ricci (reissnerNordstrom M Q) x b d
      = ssRicci (rnF M Q) (rnF₁ M Q) (rnF₂ M Q) x b d := by
  obtain ⟨hr, hf, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := (eventually_gt_nhds hr).mono fun _ h => ne_of_gt h
  have hF : ∀ᶠ s in 𝓝 (x 1), rnF M Q s ≠ 0 := eventually_rnF_ne_zero hr0 hf
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (rnF M Q) (rnF₁ M Q s) s :=
    hR.mono fun _ h => hasDerivAt_rnLapse M Q h
  have hd2 : HasDerivAt (rnF₁ M Q) (rnF₂ M Q (x 1)) (x 1) := hasDerivAt_rnLapse' M Q hr0
  exact ricci_ss hD hF hR hd2 hs b d

/-- Explicit `θθ` component: Reissner–Nordström is NOT Ricci-flat when `Q ≠ 0`. -/
theorem ricci_rn_thetaTheta {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q) :
    ricci (reissnerNordstrom M Q) x 2 2 = Q ^ 2 / (x 1) ^ 2 := by
  have hr0 : x 1 ≠ 0 := ne_of_gt hx.1
  rw [ricci_rn hx 2 2]
  simp only [ssRicci, Matrix.cons_val, Fin.isValue]
  exact rnLapse_areal M Q hr0

/-- **Reissner–Nordström has vanishing scalar curvature** — the electromagnetic
stress tensor is traceless. -/
theorem reissnerNordstrom_scalarCurvature_eq_zero {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ RNRegion M Q) : scalarCurvature (reissnerNordstrom M Q) x = 0 := by
  obtain ⟨hr, hf, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := (eventually_gt_nhds hr).mono fun _ h => ne_of_gt h
  have hF : ∀ᶠ s in 𝓝 (x 1), rnF M Q s ≠ 0 := eventually_rnF_ne_zero hr0 hf
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (rnF M Q) (rnF₁ M Q s) s :=
    hR.mono fun _ h => hasDerivAt_rnLapse M Q h
  have hd2 : HasDerivAt (rnF₁ M Q) (rnF₂ M Q (x 1)) (x 1) := hasDerivAt_rnLapse' M Q hr0
  have hA : 1 - rnF M Q (x 1) - x 1 * rnF₁ M Q (x 1) = Q ^ 2 / (x 1) ^ 2 :=
    rnLapse_areal M Q hr0
  have hB : rnF₂ M Q (x 1) / 2 + rnF₁ M Q (x 1) / x 1 = Q ^ 2 / (x 1) ^ 4 :=
    rnLapse_radial M Q hr0
  show scalarCurvature (ssMetric (rnF M Q)) x = 0
  rw [scalarCurvature_ss hD hF hR hd2 hs, hA, hB]
  field_simp
  ring1

/-- Since `R = 0`, the Einstein tensor is the Ricci tensor. -/
theorem einstein_rn_eq_ricci {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q) (b d : Fin 4) :
    einstein (reissnerNordstrom M Q) x b d = ricci (reissnerNordstrom M Q) x b d :=
  einstein_ss_of_scalarCurvature_eq_zero (reissnerNordstrom_scalarCurvature_eq_zero hx) b d

/-! ### The Maxwell sector -/

/-- `F^{μν}` for the Coulomb field.  Raising both indices of `F = (Q/r²) dt ∧ dr` with
`g^{tt}g^{rr} = −1` flips the sign: `F^{tr} = −Q/r²`. -/
theorem faradayUp_coulomb {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q) (μ ν : Fin 4) :
    faradayUp (reissnerNordstrom M Q) (coulombF Q) x μ ν
      = Matrix.of ![![0, -(Q / (x 1) ^ 2), 0, 0], ![Q / (x 1) ^ 2, 0, 0, 0],
                    ![0, 0, 0, 0], ![0, 0, 0, 0]] μ ν := by
  obtain ⟨hr, hf, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  simp only [faradayUp, reissnerNordstrom, coulombF, ssMetric_inv hf hr0 hs,
    Matrix.of_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false, mul_zero, zero_mul, add_zero, zero_add] <;>
    field_simp

/-- `F_{μα} F_ν{}^α` for the Coulomb field: nonzero only on the `tt` and `rr` diagonal. -/
private theorem faradayContract_coulomb {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q)
    (μ ν : Fin 4) :
    faradayContract (reissnerNordstrom M Q) (coulombF Q) x μ ν
      = Matrix.of ![![Q ^ 2 * rnF M Q (x 1) / (x 1) ^ 4, 0, 0, 0],
                    ![0, -(Q ^ 2 / ((x 1) ^ 4 * rnF M Q (x 1))), 0, 0],
                    ![0, 0, 0, 0], ![0, 0, 0, 0]] μ ν := by
  obtain ⟨hr, hf, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  simp only [faradayContract, reissnerNordstrom, coulombF, ssMetric_inv hf hr0 hs,
    Matrix.of_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false, mul_zero, zero_mul, add_zero, zero_add] <;>
    field_simp

/-- The electromagnetic invariant: `F_{αβ}F^{αβ} = −2Q²/r⁴`. -/
theorem faradayInvariant_coulomb {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ RNRegion M Q) :
    faradayInvariant (reissnerNordstrom M Q) (coulombF Q) x = -(2 * Q ^ 2 / (x 1) ^ 4) := by
  have hr0 : x 1 ≠ 0 := ne_of_gt hx.1
  simp only [faradayInvariant, faradayUp_coulomb hx, coulombF, Matrix.of_apply,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, mul_zero, add_zero, zero_add]
  field_simp
  ring1

/-! ### The Einstein equation with the Maxwell stress tensor -/

/-- `8π · (1/4π) = 2`.  Isolated so that the sixteen component goals are `π`-free. -/
private lemma eight_pi_mul_quarter_pi_inv (z : ℝ) :
    8 * Real.pi * (1 / (4 * Real.pi) * z) = 2 * z := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring1

/-- **THE FLAGSHIP.  The Einstein tensor of Reissner–Nordström is 8π times the
Maxwell stress-energy tensor of the Coulomb field**: `G_{μν} = 8π T_{μν}`.

All sixteen components, on the whole chart region.  Verified against an independent sympy
oracle and against a separate computer-algebra curvature engine before the Lean proof was attempted: the
residual `G_μν − 8π T_μν` is exactly zero in every component. -/
theorem reissnerNordstrom_einstein_eq_maxwell {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ RNRegion M Q) (b d : Fin 4) :
    einstein (reissnerNordstrom M Q) x b d
      = 8 * Real.pi * stressEM (reissnerNordstrom M Q) (coulombF Q) x b d := by
  obtain ⟨hr, hf, hs⟩ := id hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  have hA : 1 - rnF M Q (x 1) - x 1 * rnF₁ M Q (x 1) = Q ^ 2 / (x 1) ^ 2 :=
    rnLapse_areal M Q hr0
  have hB : rnF₂ M Q (x 1) / 2 + rnF₁ M Q (x 1) / x 1 = Q ^ 2 / (x 1) ^ 4 :=
    rnLapse_radial M Q hr0
  rw [einstein_rn_eq_ricci hx b d, ricci_rn hx b d]
  simp only [stressEM]
  rw [faradayContract_coulomb hx, faradayInvariant_coulomb hx,
    eight_pi_mul_quarter_pi_inv]
  simp only [reissnerNordstrom, ssMetric_apply, ssRicci, Matrix.of_apply]
  fin_cases b <;> fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false]
  -- `ring1`, not `ring`: Mathlib's `ring` falls back to `ring_nf` and *succeeds* without
  -- closing the goal, so a `first` alternation would commit to it (see the trap notes in `README.md`).
  all_goals first
    | ring1
    | (rw [hA]; field_simp; ring1)
    | (rw [hB]; ring1)

end GRLab
