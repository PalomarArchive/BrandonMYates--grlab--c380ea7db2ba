/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.SSEinstein

/-!
# Two cheap instantiations of `ricci_ss`

Both are one-line specialisations of `GRLab.ricci_ss` — the Ricci tensor of the static
spherically symmetric chart for an *arbitrary* lapse — followed by scalar algebra.  They
cost almost nothing and they pin the framework from two opposite directions.

* **Static de Sitter**, `f = 1 − r²/L²`.  An **Einstein space**: `R_{μν} = (3/L²) g_{μν}`,
  scalar curvature `12/L²`.  This is the maximally symmetric positive-curvature vacuum, and
  it certifies that `GRLab.ricci` returns a genuinely nonzero, correctly-signed tensor.
* **Minkowski in spherical coordinates**, `f = 1`.  Ricci-flat.  The sanity check at the
  other end: the areal-radius chart of flat space has nine nonvanishing Christoffel
  symbols, so "all the Γ's are zero" is *not* why the Schwarzschild computation gives zero.

## Brackets

`GRLab.ricci_ss` reduces everything to the two scalars `A = 1 − f − r f′` (angular block)
and `B = f″/2 + f′/r` (radial block), with

  `R_tt = f · B`, `R_rr = −B/f`, `R_θθ = A`, `R_φφ = sin²θ · A`,   `R = 2A/r² − 2B`.

| solution | `f` | `A` | `B` | `R` |
|---|---|---|---|---|
| Minkowski (spherical) | `1` | `0` | `0` | `0` |
| static de Sitter | `1 − r²/L²` | `3r²/L²` | `−3/L²` | `12/L²` |

Both rows were produced by an independent sympy computation of `GRLab`'s exact index
formulas and cross-checked against a separate computer-algebra curvature engine (the static de Sitter and Minkowski entry points); see `README.md`.
-/

namespace GRLab

open Matrix Filter Topology

/-! ## Static de Sitter -/

/-- The static de Sitter lapse `f(r) = 1 − r²/L²`, with its first and second derivatives. -/
noncomputable def dsF (L : ℝ) : ℝ → ℝ := fun s => 1 - s ^ 2 / L ^ 2
noncomputable def dsF₁ (L : ℝ) : ℝ → ℝ := fun s => -(2 * s / L ^ 2)
noncomputable def dsF₂ (L : ℝ) : ℝ → ℝ := fun _ => -(2 / L ^ 2)

/-- **The static de Sitter metric** with Hubble length `L`. -/
noncomputable def deSitterStatic (L : ℝ) : MetricFn 4 := ssMetric (dsF L)

/-- The region on which the static patch chart is a chart: `r > 0`, off the cosmological
horizon `r = L`, off the poles. -/
def DSRegion (L : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ dsF L (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

theorem hasDerivAt_dsF (L : ℝ) (r : ℝ) : HasDerivAt (dsF L) (dsF₁ L r) r := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  exact ((h1.div_const (L ^ 2)).const_sub 1).congr_deriv (by simp only [dsF₁])

theorem hasDerivAt_dsF' (L : ℝ) (r : ℝ) : HasDerivAt (dsF₁ L) (dsF₂ L r) r :=
  ((((hasDerivAt_id' r).const_mul 2).div_const (L ^ 2)).neg).congr_deriv (by
    simp only [dsF₂]
    ring)

theorem deSitterStatic_isSymm (L : ℝ) : IsSymmetricMetric (deSitterStatic L) :=
  ssMetric_isSymm _

/-- The static patch is open in the radial direction. -/
theorem eventually_dsF_ne_zero {L r : ℝ} (h : dsF L r ≠ 0) : ∀ᶠ s in 𝓝 r, dsF L s ≠ 0 :=
  (hasDerivAt_dsF L r).continuousAt.eventually_ne h

/-- The angular bracket for static de Sitter: `1 − f − r f′ = 3r²/L²`. -/
theorem dsLapse_areal (L : ℝ) {r : ℝ} (hL : L ≠ 0) :
    1 - dsF L r - r * dsF₁ L r = 3 * r ^ 2 / L ^ 2 := by
  simp only [dsF, dsF₁]
  field_simp
  ring

/-- The radial bracket for static de Sitter: `f″/2 + f′/r = −3/L²`. -/
theorem dsLapse_radial (L : ℝ) {r : ℝ} (hL : L ≠ 0) (hr : r ≠ 0) :
    dsF₂ L r / 2 + dsF₁ L r / r = -(3 / L ^ 2) := by
  simp only [dsF₁, dsF₂]
  field_simp
  ring

theorem deSitterStatic_isUnit_det {L : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ DSRegion L) :
    IsUnit (deSitterStatic L x).det :=
  ssMetric_isUnit_det hx.2.1 (ne_of_gt hx.1) hx.2.2

/-- **Static de Sitter is an Einstein space:** `R_{μν} = (3/L²) g_{μν}`.

Every component of the Ricci tensor is `3/L²` times the corresponding metric component,
so the metric solves the vacuum Einstein equations with cosmological constant
`Λ = 3/L²`. -/
theorem ricci_deSitterStatic {L : ℝ} {x : Fin 4 → ℝ} (hL : L ≠ 0) (hx : x ∈ DSRegion L)
    (b d : Fin 4) :
    ricci (deSitterStatic L) x b d = (3 / L ^ 2) * deSitterStatic L x b d := by
  obtain ⟨hr, hf, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := (eventually_gt_nhds hr).mono fun _ h => ne_of_gt h
  have hF : ∀ᶠ s in 𝓝 (x 1), dsF L s ≠ 0 := eventually_dsF_ne_zero hf
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (dsF L) (dsF₁ L s) s :=
    Filter.Eventually.of_forall fun s => hasDerivAt_dsF L s
  have hd2 : HasDerivAt (dsF₁ L) (dsF₂ L (x 1)) (x 1) := hasDerivAt_dsF' L (x 1)
  have hA : 1 - dsF L (x 1) - x 1 * dsF₁ L (x 1) = 3 * (x 1) ^ 2 / L ^ 2 := dsLapse_areal L hL
  have hB : dsF₂ L (x 1) / 2 + dsF₁ L (x 1) / x 1 = -(3 / L ^ 2) := dsLapse_radial L hL hr0
  show ricci (ssMetric (dsF L)) x b d = (3 / L ^ 2) * ssMetric (dsF L) x b d
  rw [ricci_ss hD hF hR hd2 hs b d]
  fin_cases b <;> fin_cases d <;>
    simp only [ssRicci, ssMetric_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val, reduceIte, Fin.reduceEq, if_false]
  -- `ring1` not `ring`, and the `rw …; ring1` pairs before the bare `rw`: see the trap notes in `README.md`.
  all_goals first
    | ring1
    | (rw [hA]; ring1)
    | rw [hA]
    | (rw [hB]; ring1)

/-- **The scalar curvature of static de Sitter is `12/L²`.**  Constant, as it must be for a
maximally symmetric space, and positive — de Sitter, not anti-de Sitter. -/
theorem deSitterStatic_scalarCurvature {L : ℝ} {x : Fin 4 → ℝ} (hL : L ≠ 0)
    (hx : x ∈ DSRegion L) : scalarCurvature (deSitterStatic L) x = 12 / L ^ 2 := by
  obtain ⟨hr, hf, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt hr
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := (eventually_gt_nhds hr).mono fun _ h => ne_of_gt h
  have hF : ∀ᶠ s in 𝓝 (x 1), dsF L s ≠ 0 := eventually_dsF_ne_zero hf
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (dsF L) (dsF₁ L s) s :=
    Filter.Eventually.of_forall fun s => hasDerivAt_dsF L s
  have hd2 : HasDerivAt (dsF₁ L) (dsF₂ L (x 1)) (x 1) := hasDerivAt_dsF' L (x 1)
  show scalarCurvature (ssMetric (dsF L)) x = 12 / L ^ 2
  rw [scalarCurvature_ss hD hF hR hd2 hs, dsLapse_areal L hL, dsLapse_radial L hL hr0]
  field_simp
  ring1

/-- **Static de Sitter solves the vacuum Einstein equations with cosmological constant**
`Λ = 3/L²`: `G_{μν} + Λ g_{μν} = 0`, stated here as `G_{μν} = −(3/L²) g_{μν}`. -/
theorem einstein_deSitterStatic {L : ℝ} {x : Fin 4 → ℝ} (hL : L ≠ 0) (hx : x ∈ DSRegion L)
    (b d : Fin 4) :
    einstein (deSitterStatic L) x b d = -(3 / L ^ 2) * deSitterStatic L x b d := by
  unfold einstein
  rw [ricci_deSitterStatic hL hx b d, deSitterStatic_scalarCurvature hL hx]
  ring

/-! ## Minkowski in spherical coordinates -/

/-- The constant lapse `f = 1`. -/
noncomputable def flatF : ℝ → ℝ := fun _ => 1
noncomputable def flatF₁ : ℝ → ℝ := fun _ => 0

/-- **Minkowski space in spherical coordinates**,
`ds² = −dt² + dr² + r²dθ² + r² sin²θ dφ²`. -/
noncomputable def minkowskiSpherical : MetricFn 4 := ssMetric flatF

theorem minkowskiSpherical_isSymm : IsSymmetricMetric minkowskiSpherical :=
  ssMetric_isSymm _

/-- **Minkowski space in spherical coordinates is Ricci-flat.**

The point of this sanity check is that the areal-radius chart of *flat* space still has
nine nonvanishing Christoffel symbols (`Γ^r_{θθ} = −r`, `Γ^θ_{rθ} = 1/r`,
`Γ^φ_{θφ} = cotθ`, …).  So `GRLab.riemann` returning zero here is a statement about
cancellation among nonzero connection coefficients, not about a trivially empty table. -/
theorem minkowskiSpherical_ricciFlat {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : RicciFlatAt minkowskiSpherical x := by
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := continuousAt_id.eventually_ne hr
  have hF : ∀ᶠ s in 𝓝 (x 1), flatF s ≠ 0 :=
    Filter.Eventually.of_forall fun _ => one_ne_zero
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt flatF (flatF₁ s) s :=
    Filter.Eventually.of_forall fun s => hasDerivAt_const s (1 : ℝ)
  have hd2 : HasDerivAt flatF₁ (flatF₁ (x 1)) (x 1) := hasDerivAt_const (x 1) (0 : ℝ)
  intro b d
  show ricci (ssMetric flatF) x b d = 0
  rw [ricci_ss hD hF hR hd2 hs b d]
  fin_cases b <;> fin_cases d <;>
    simp only [ssRicci, flatF, flatF₁, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val] <;>
    norm_num

/-- Minkowski in spherical coordinates has vanishing scalar curvature. -/
theorem minkowskiSpherical_scalarCurvature_eq_zero {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : scalarCurvature minkowskiSpherical x = 0 := by
  unfold scalarCurvature
  exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by
    rw [minkowskiSpherical_ricciFlat hr hs b d]; ring

/-- Minkowski in spherical coordinates solves the vacuum equations, `G_{μν} = 0`. -/
theorem minkowskiSpherical_einstein_eq_zero {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) : einstein minkowskiSpherical x b d = 0 := by
  unfold einstein
  rw [minkowskiSpherical_ricciFlat hr hs b d, minkowskiSpherical_scalarCurvature_eq_zero hr hs]
  ring

end GRLab
