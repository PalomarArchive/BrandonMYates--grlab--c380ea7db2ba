/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.VaidyaGamma

/-!
# The Vaidya solution: Ricci is rank-at-most-one null dust (rank one wherever m′(v) ≠ 0)

**The non-static flagship of `GRLab`.**  For the ingoing Eddington–Finkelstein metric

  `ds² = −(1 − 2m(v)/r) dv² + 2 dv dr + r² dθ² + r² sin²θ dφ²`

with an arbitrary differentiable mass function `m : ℝ → ℝ`,

  `R_{μν} = (2 m′(v)/r²) δ^v_μ δ^v_ν`,   `R = 0`,   `G_{μν} = R_{μν}`.

The Ricci tensor is **null** and of **rank at most one** (rank one wherever m′(v) ≠ 0): it is a positive multiple of `l_μ l_ν` with
`l_μ = δ^v_μ` the ingoing null covector (`g^{μν} l_μ l_ν = g^{vv} = 0`).  That is precisely
the statement that Vaidya is the field of a radial flux of null dust with energy density
`m′(v)/(4π r²)`.  The vanishing of the scalar curvature is not an extra computation: it is
`R = g^{μν}R_{μν} = g^{vv} R_{vv}`, and `g^{vv} = 0`.

This is the metric the author's junction-condition programme glues across null and
timelike shells, so the sign conventions matter and are stated explicitly:
signature `(−,+,+,+)`, `G = c = 1`, coordinates `x 0 = v`, `x 1 = r`, `x 2 = θ`, `x 3 = φ`,
and `m′ > 0` is **ingoing** radiation (the mass grows to the future).

Every value was fixed by an independent sympy computation of `GRLab`'s exact index formulas
and cross-checked component-by-component against a separate computer-algebra curvature engine:
64/64 Christoffel symbols, 16/16 Ricci components, 16/16 Einstein components, zero
mismatches.  See `README.md`.

## Regularity

`m` is assumed only **once** differentiable, on a neighbourhood of `v`.  See
`GRLab/VaidyaChart.lean` for why that suffices even though the full `∂_v Γ` table contains
an `m″`.
-/

namespace GRLab

open Matrix Filter Topology

/-! ### The sixteen Ricci components

One declaration per component.  A single `fin_cases b <;> fin_cases d <;> … <;> field_simp
<;> ring` chain shares one heartbeat budget across all sixteen goals and times out; split
into declarations it elaborates quickly.  See the trap notes in `README.md`. -/

section Components
variable {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
  (hp3 : ∀ a c d, pderiv 3 (fun y => vGamma m m₁ y a c d) x = 0)
  (hp0r : ∀ c d, pderiv 0 (fun y => vGamma m m₁ y 0 c d) x = vDGammaV m₁ x c d)
  (hp0t : ∀ a b, pderiv 0 (fun y => vGamma m m₁ y a a b) x = vDGammaVtr m₁ x a b)
  (hpr : ∀ a c d, pderiv 1 (fun y => vGamma m m₁ y a c d) x = vDGammaR m m₁ x a c d)
  (hpt : ∀ a c d, pderiv 2 (fun y => vGamma m m₁ y a c d) x = vDGammaT m x a c d)
  (hg  : ∀ a c d, christoffel (vaidyaMetric m) x a c d = vGamma m m₁ x a c d)
  (hb  : ∀ (c a e g : Fin 4), pderiv c (fun y => christoffel (vaidyaMetric m) y a e g) x
          = pderiv c (fun y => vGamma m m₁ y a e g) x)
  (hr0 : x 1 ≠ 0) (hs0 : Real.sin (x 2) ≠ 0)

/-! #### The twelve components with `d ≠ v`

For these the `∂_v` **trace** table is never reached: the only `pderiv 0` the contraction
produces is `∂_v Γ^v_{db}` from the `a = v` row, and the trace term `∂_d Γ^a_{ab}` carries
`d ≠ 0`.  So `hp0t` is genuinely absent from their hypotheses — the linter confirms it. -/

section OffTime
include hp3 hp0r hpr hpt hg hb hr0 hs0

private theorem ricci_v_01 : ricci (vaidyaMetric m) x 0 1 = vRicci m₁ x 0 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_02 : ricci (vaidyaMetric m) x 0 2 = vRicci m₁ x 0 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_03 : ricci (vaidyaMetric m) x 0 3 = vRicci m₁ x 0 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_11 : ricci (vaidyaMetric m) x 1 1 = vRicci m₁ x 1 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_12 : ricci (vaidyaMetric m) x 1 2 = vRicci m₁ x 1 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_13 : ricci (vaidyaMetric m) x 1 3 = vRicci m₁ x 1 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_21 : ricci (vaidyaMetric m) x 2 1 = vRicci m₁ x 2 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_22 : ricci (vaidyaMetric m) x 2 2 = vRicci m₁ x 2 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  simp only [Real.cos_sq']
  ring1

private theorem ricci_v_23 : ricci (vaidyaMetric m) x 2 3 = vRicci m₁ x 2 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_31 : ricci (vaidyaMetric m) x 3 1 = vRicci m₁ x 3 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_32 : ricci (vaidyaMetric m) x 3 2 = vRicci m₁ x 3 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_33 : ricci (vaidyaMetric m) x 3 3 = vRicci m₁ x 3 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  simp only [Real.cos_sq']
  ring1

end OffTime

/-! #### The four components with `d = v`

Here the trace term is `∂_v Γ^a_{ab}`, so `hp0t` is required.  `R_{vv}` is the only
nonvanishing component of the whole tensor. -/

section OnTime
include hp3 hp0r hp0t hpr hpt hg hb hr0 hs0

private theorem ricci_v_00 : ricci (vaidyaMetric m) x 0 0 = vRicci m₁ x 0 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hp0t, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaVtr, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_10 : ricci (vaidyaMetric m) x 1 0 = vRicci m₁ x 1 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hp0t, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaVtr, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_20 : ricci (vaidyaMetric m) x 2 0 = vRicci m₁ x 2 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hp0t, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaVtr, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

private theorem ricci_v_30 : ricci (vaidyaMetric m) x 3 0 = vRicci m₁ x 3 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp3, hp0r, hp0t, hpr, hpt, hg]
  simp only [vGamma, vDGammaV, vDGammaVtr, vDGammaR, vDGammaT, vRicci, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  field_simp
  ring1

end OnTime

end Components

/-! ### The Ricci tensor of the Vaidya metric -/

/-- **The Ricci tensor of the ingoing Vaidya metric.**

`R_{vv} = 2 m′(v)/r²` and every other component vanishes, for an arbitrary mass function
`m` differentiable near `v`.  The chart hypotheses are only `r ≠ 0` near `r` and
`sin θ ≠ 0`: unlike the static spherical chart there is **no horizon condition**, because
ingoing Eddington–Finkelstein coordinates are regular across `r = 2m`. -/
theorem ricci_vaidya {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    ricci (vaidyaMetric m) x b d = vRicci m₁ x b d := by
  have hr0 : x 1 ≠ 0 := hR.self_of_nhds
  have hx : x ∈ vGood m m₁ := ⟨hr0, hs, hD.self_of_nhds⟩
  have hg : ∀ a c d, christoffel (vaidyaMetric m) x a c d = vGamma m m₁ x a c d :=
    fun a c d => christoffel_vaidya hx.2.2 hr0 hs a c d
  have hb : ∀ (c a e g : Fin 4), pderiv c (fun y => christoffel (vaidyaMetric m) y a e g) x
      = pderiv c (fun y => vGamma m m₁ y a e g) x := by
    intro c a e g
    fin_cases c
    · exact pderiv_congr_of_mem (eventually_vGood_v hD hr0 hs)
        (fun y hy => christoffel_vaidya hy.2.2 hy.1 hy.2.1 a e g)
    · exact pderiv_congr_of_mem (eventually_vGood_r hR hx)
        (fun y hy => christoffel_vaidya hy.2.2 hy.1 hy.2.1 a e g)
    · exact pderiv_congr_of_mem (eventually_vGood_theta hx)
        (fun y hy => christoffel_vaidya hy.2.2 hy.1 hy.2.1 a e g)
    · exact pderiv_congr_of_mem (eventually_vGood_phi hx)
        (fun y hy => christoffel_vaidya hy.2.2 hy.1 hy.2.1 a e g)
  have hp3 := pderiv_vGamma_phi m m₁ x
  have hp0r : ∀ c d, pderiv 0 (fun y => vGamma m m₁ y 0 c d) x = vDGammaV m₁ x c d :=
    fun c d => pderiv_vGamma_v_row hx.2.2 c d
  have hp0t : ∀ a b, pderiv 0 (fun y => vGamma m m₁ y a a b) x = vDGammaVtr m₁ x a b :=
    fun a b => pderiv_vGamma_v_trace hx.2.2 a b
  have hpr : ∀ a c d, pderiv 1 (fun y => vGamma m m₁ y a c d) x = vDGammaR m m₁ x a c d :=
    fun a c d => pderiv_vGamma_r hr0 a c d
  have hpt : ∀ a c d, pderiv 2 (fun y => vGamma m m₁ y a c d) x = vDGammaT m x a c d :=
    fun a c d => pderiv_vGamma_th hs a c d
  fin_cases b <;> fin_cases d
  · exact ricci_v_00 hp3 hp0r hp0t hpr hpt hg hb hr0 hs
  · exact ricci_v_01 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_02 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_03 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_10 hp3 hp0r hp0t hpr hpt hg hb hr0 hs
  · exact ricci_v_11 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_12 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_13 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_20 hp3 hp0r hp0t hpr hpt hg hb hr0 hs
  · exact ricci_v_21 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_22 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_23 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_30 hp3 hp0r hp0t hpr hpt hg hb hr0 hs
  · exact ricci_v_31 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_32 hp3 hp0r hpr hpt hg hb hr0 hs
  · exact ricci_v_33 hp3 hp0r hpr hpt hg hb hr0 hs

/-- **The Ricci tensor of Vaidya is rank-at-most-one null dust (rank one wherever m′(v) ≠ 0)**:
`R_{μν} = (2 m′(v)/r²) δ^v_μ δ^v_ν`. -/
theorem ricci_vaidya_null_dust {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    ricci (vaidyaMetric m) x b d
      = 2 * m₁ (x 0) / (x 1) ^ 2 * (if b = 0 then (1 : ℝ) else 0)
          * (if d = 0 then (1 : ℝ) else 0) := by
  rw [ricci_vaidya hD hR hs b d]
  fin_cases b <;> fin_cases d <;>
    simp only [vRicci, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false] <;>
    ring

/-- The `vv` component explicitly: `R_{vv} = 2 m′(v)/r²`.  Nonzero exactly when the mass
function is changing, so the framework detects the radiation. -/
theorem ricci_vaidya_vv {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    ricci (vaidyaMetric m) x 0 0 = 2 * m₁ (x 0) / (x 1) ^ 2 := by
  rw [ricci_vaidya hD hR hs 0 0]
  simp [vRicci]

/-- **The scalar curvature of Vaidya vanishes.**

This is *not* a second computation: `R = g^{μν}R_{μν}`, the only nonvanishing Ricci
component is `R_{vv}`, and `g^{vv} = 0` — the Ricci tensor is null.  It is the same
mechanism that makes null dust traceless. -/
theorem vaidya_scalarCurvature_eq_zero {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : scalarCurvature (vaidyaMetric m) x = 0 := by
  have hr0 : x 1 ≠ 0 := hR.self_of_nhds
  unfold scalarCurvature
  simp only [Fin.sum_univ_four, ricci_vaidya hD hR hs, vaidyaMetric_inv hr0 hs, vaidyaInv,
    vRicci, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  ring

/-- **The Einstein tensor of Vaidya equals its Ricci tensor**, since `R = 0`.  So
`G_{μν} = (2 m′(v)/r²) δ^v_μ δ^v_ν`: Vaidya solves the Einstein equations with a pure
null-dust source of energy density `m′(v)/(4π r²)`. -/
theorem einstein_vaidya {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    einstein (vaidyaMetric m) x b d = vRicci m₁ x b d := by
  unfold einstein
  rw [ricci_vaidya hD hR hs b d, vaidya_scalarCurvature_eq_zero hD hR hs]
  ring

/-- **Vaidya is a vacuum exactly where the mass function is stationary.**
The radiating solution degenerates to Schwarzschild precisely when `m′(v) = 0`. -/
theorem vaidya_ricciFlatAt_iff {m m₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    RicciFlatAt (vaidyaMetric m) x ↔ m₁ (x 0) = 0 := by
  have hr0 : x 1 ≠ 0 := hR.self_of_nhds
  constructor
  · intro h
    have h00 := h 0 0
    rw [ricci_vaidya hD hR hs 0 0] at h00
    simp only [vRicci, Matrix.cons_val_zero, Fin.isValue] at h00
    field_simp at h00
    linarith
  · intro h b d
    rw [ricci_vaidya hD hR hs b d]
    fin_cases b <;> fin_cases d <;>
      simp only [vRicci, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals simp only [h, mul_zero, zero_div]

end GRLab
