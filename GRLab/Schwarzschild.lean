/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.SSRicci
import GRLab.Lapse

/-!
# The Schwarzschild metric is Ricci-flat

**The flagship theorem of `GRLab`.**  In Schwarzschild coordinates `(t, r, θ, φ)`,

  `ds² = −(1 − 2M/r) dt² + (1 − 2M/r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`

satisfies the vacuum Einstein equations `R_{μν} = 0` on the exterior region `r > 2M`
(with `θ` away from the coordinate poles, where the chart itself degenerates).

The proof carries no calculus of its own.  All of it lives in `GRLab.ricci_ss`, which
computes the Ricci tensor of a static spherically symmetric metric for an *arbitrary*
lapse `f`; here that general answer is specialised to `f = 1 − 2M/r` and the two resulting
brackets are killed by the scalar identities `GRLab.schwLapse_areal` and
`GRLab.schwLapse_radial`.
-/

namespace GRLab

open Matrix Filter Topology

/-- The Schwarzschild lapse `f(r) = 1 − 2M/r`, its derivative and its second derivative. -/
noncomputable def schwF (M : ℝ) : ℝ → ℝ := fun s => 1 - 2 * M / s
noncomputable def schwF₁ (M : ℝ) : ℝ → ℝ := fun s => 2 * M / s ^ 2
noncomputable def schwF₂ (M : ℝ) : ℝ → ℝ := fun s => -(4 * M / s ^ 3)

/-- **The Schwarzschild metric** in Schwarzschild coordinates, mass `M`, `G = c = 1`. -/
noncomputable def schwarzschild (M : ℝ) : MetricFn 4 := ssMetric (schwF M)

lemma schwarzschild_apply (M : ℝ) (x : Fin 4 → ℝ) :
    schwarzschild M x = Matrix.diagonal
      ![-(1 - 2 * M / x 1), (1 - 2 * M / x 1)⁻¹, (x 1) ^ 2,
        (x 1) ^ 2 * Real.sin (x 2) ^ 2] := rfl

theorem schwarzschild_isSymm (M : ℝ) : IsSymmetricMetric (schwarzschild M) :=
  ssMetric_isSymm _

/-! ### The exterior region -/

/-- The Schwarzschild exterior: `r > 2M`, `r > 0`, and `θ` off the coordinate poles. -/
def SchwExterior (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ 2 * M < x 1 ∧ Real.sin (x 2) ≠ 0}

theorem schwarzschild_isUnit_det {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ SchwExterior M) :
    IsUnit (schwarzschild M x).det :=
  ssMetric_isUnit_det (schwLapse_ne_zero hx.1 hx.2.1) (ne_of_gt hx.1) hx.2.2

/-! ### The vacuum field equations -/

/-- **Schwarzschild solves the vacuum Einstein equations.**  On the exterior region
`r > 2M`, every component of the Ricci tensor of the Schwarzschild metric vanishes. -/
theorem schwarzschild_ricciFlat {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ SchwExterior M) :
    RicciFlatAt (schwarzschild M) x := by
  obtain ⟨hr, hM, hs⟩ := hx
  have hnbhd : ∀ᶠ s in 𝓝 (x 1), (0 < s ∧ 2 * M < s) := eventually_schwLapse_ne_zero hr hM
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := hnbhd.mono fun s hs => ne_of_gt hs.1
  have hF : ∀ᶠ s in 𝓝 (x 1), schwF M s ≠ 0 :=
    hnbhd.mono fun s h => schwLapse_ne_zero h.1 h.2
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (schwF M) (schwF₁ M s) s :=
    hR.mono fun s h => hasDerivAt_schwLapse M h
  have hd2 : HasDerivAt (schwF₁ M) (schwF₂ M (x 1)) (x 1) :=
    hasDerivAt_schwLapse' M (ne_of_gt hr)
  intro b d
  show ricci (ssMetric (schwF M)) x b d = 0
  rw [ricci_ss hD hF hR hd2 hs b d]
  -- the two brackets vanish identically for the Schwarzschild lapse
  have hA : 1 - schwF M (x 1) - x 1 * schwF₁ M (x 1) = 0 :=
    schwLapse_areal M (ne_of_gt hr)
  have hB : schwF₂ M (x 1) / 2 + schwF₁ M (x 1) / x 1 = 0 :=
    schwLapse_radial M (ne_of_gt hr)
  fin_cases b <;> fin_cases d <;>
    simp only [ssRicci, Fin.isValue] <;>
    simp [hA, hB]

/-- **Schwarzschild solves the vacuum Einstein equations in Einstein-tensor form**,
`G_{μν} = 0`, obtained from Ricci-flatness through the general `n ≠ 2` equivalence rather
than by a second computation. -/
theorem schwarzschild_einstein_eq_zero {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ SchwExterior M)
    (b d : Fin 4) : einstein (schwarzschild M) x b d = 0 :=
  (einstein_eq_zero_iff_ricciFlat (schwarzschild_isSymm M) (schwarzschild_isUnit_det hx)
    (by norm_num)).mpr (schwarzschild_ricciFlat hx) b d

/-! ### Schwarzschild–de Sitter: a Λ-vacuum, and a nonvanishing-curvature check

Two jobs at once.  Mathematically this is the `Λ`-vacuum solution used throughout the
junction-condition literature.  Methodologically it certifies that `GRLab.ricci` is not
accidentally identically zero, and it pins the **sign** of the curvature convention inside
Lean: `R_{μν} = +Λ g_{μν}`, so positive `Λ` gives positive curvature. -/

/-- The Schwarzschild–de Sitter lapse `f(r) = 1 − 2M/r − Λr²/3` and its derivatives. -/
noncomputable def sdsF (M Λ : ℝ) : ℝ → ℝ := fun s => 1 - 2 * M / s - Λ * s ^ 2 / 3
noncomputable def sdsF₁ (M Λ : ℝ) : ℝ → ℝ := fun s => 2 * M / s ^ 2 - 2 * Λ * s / 3
noncomputable def sdsF₂ (M Λ : ℝ) : ℝ → ℝ := fun s => -(4 * M / s ^ 3) - 2 * Λ / 3

/-- **Schwarzschild–de Sitter is an Einstein space:** `R_{μν} = Λ g_{μν}`, i.e. it solves
the vacuum Einstein equations with cosmological constant `Λ`. -/
theorem ricci_sds {M Λ : ℝ} {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (hF : ∀ᶠ s in 𝓝 (x 1), sdsF M Λ s ≠ 0) (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0) (b d : Fin 4) :
    ricci (ssMetric (sdsF M Λ)) x b d = Λ * ssMetric (sdsF M Λ) x b d := by
  have hf0 : sdsF M Λ (x 1) ≠ 0 := hF.self_of_nhds
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (sdsF M Λ) (sdsF₁ M Λ s) s :=
    hR.mono fun s h => hasDerivAt_sdsLapse M Λ h
  have hd2 : HasDerivAt (sdsF₁ M Λ) (sdsF₂ M Λ (x 1)) (x 1) := hasDerivAt_sdsLapse' M Λ hr
  have hA : 1 - sdsF M Λ (x 1) - x 1 * sdsF₁ M Λ (x 1) = Λ * (x 1) ^ 2 :=
    sdsLapse_areal M Λ hr
  have hB : sdsF₂ M Λ (x 1) / 2 + sdsF₁ M Λ (x 1) / x 1 = -Λ := sdsLapse_radial M Λ hr
  rw [ricci_ss hD hF hR hd2 hs b d]
  fin_cases b <;> fin_cases d <;>
    simp only [ssRicci, ssMetric_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val, reduceIte, Fin.reduceEq, if_false]
  -- Two `first`-alternation hazards, both live here.  `ring1` not `ring`: Mathlib's `ring`
  -- falls back to `ring_nf` and *succeeds* without closing the goal.  And a bare `rw [h]`
  -- also succeeds without closing, so the `rw … ; ring1` pairs must come first.
  all_goals first
    | ring1
    | (rw [hA]; ring1)
    | rw [hA]
    | (rw [hB]; ring1)

/-- **The framework detects nonzero curvature.**  For `Λ ≠ 0` and `r ≠ 0` the `θθ` Ricci
component of Schwarzschild–de Sitter is `Λ r² ≠ 0`, so `GRLab.ricci` is not identically
zero, and its sign tracks the sign of `Λ`. -/
theorem ricci_deSitter_thetaTheta {M Λ : ℝ} {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (hF : ∀ᶠ s in 𝓝 (x 1), sdsF M Λ s ≠ 0)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0) :
    ricci (ssMetric (sdsF M Λ)) x 2 2 = Λ * (x 1) ^ 2 := by
  rw [ricci_sds hr hs hF hR 2 2, ssMetric_apply]
  simp

/-- The scalar curvature of Schwarzschild vanishes on the exterior. -/
theorem schwarzschild_scalarCurvature_eq_zero {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ SchwExterior M) : scalarCurvature (schwarzschild M) x = 0 := by
  unfold scalarCurvature
  exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by
    rw [schwarzschild_ricciFlat hx b d]; ring

end GRLab
