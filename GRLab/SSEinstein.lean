/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.SSRicci

/-!
# Scalar curvature and the Einstein tensor of the static spherically symmetric chart

`GRLab.SSRicci.ricci_ss` computes the Ricci tensor of

  `ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`

for an *arbitrary* lapse `f`.  Contracting it with the inverse metric
`diag(−1/f, f, 1/r², 1/(r² sin²θ))` collapses the four diagonal Ricci components onto the
two scalar brackets of `GRLab/Lapse.lean`,

  `A(r) := 1 − f − r f′`   (areal / angular block),
  `B(r) := f″/2 + f′/r`    (radial block),

giving the **Ricci scalar**

  `R = 2A/r² − 2B`.

The two `tt`/`rr` contributions each contribute `−B` (the lapse cancels), and the two
angular contributions each contribute `A/r²` (the `sin²θ` cancels).

Values, cross-checked against an independent sympy implementation of the exact index
formulas used here and against a separate computer-algebra curvature engine:

| solution                | `A`       | `B`       | `R = 2A/r² − 2B` |
| ----------------------- | --------- | --------- | ---------------- |
| Schwarzschild           | `0`       | `0`       | `0`              |
| Reissner–Nordström      | `Q²/r²`   | `Q²/r⁴`   | `0`              |
| Schwarzschild–de Sitter | `Λr²`     | `−Λ`      | `4Λ`             |
| static de Sitter        | `Λr²`     | `−Λ`      | `12/L²` (`Λ = 3/L²`) |

The Reissner–Nordström row is the tracelessness of the Maxwell stress tensor, and it is
what makes `GRLab.ReissnerNordstrom` able to read the Einstein tensor straight off the
Ricci tensor; that is the second theorem here.
-/

namespace GRLab

open Matrix Filter Topology

/-- **The Ricci scalar of a static spherically symmetric chart with arbitrary lapse.**

`R = gᵇᵈ R_{bd} = 2(1 − f − r f′)/r² − 2(f″/2 + f′/r)`, i.e. `R = 2A/r² − 2B` in the
notation of `GRLab/Lapse.lean`.  The hypotheses are exactly those of `GRLab.ricci_ss`:
`f₁ = f′` on a neighbourhood of the areal radius, `f₂ (r) = f″(r)`, and the chart
nondegenerate near `r` (`f ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`). -/
theorem scalarCurvature_ss {f f₁ f₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt f (f₁ s) s)
    (hF : ∀ᶠ s in 𝓝 (x 1), f s ≠ 0)
    (hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0)
    (hd2 : HasDerivAt f₁ (f₂ (x 1)) (x 1))
    (hs : Real.sin (x 2) ≠ 0) :
    scalarCurvature (ssMetric f) x
      = 2 * (1 - f (x 1) - x 1 * f₁ (x 1)) / (x 1) ^ 2
        - 2 * (f₂ (x 1) / 2 + f₁ (x 1) / x 1) := by
  have hr0 : x 1 ≠ 0 := hR.self_of_nhds
  have hf0 : f (x 1) ≠ 0 := hF.self_of_nhds
  unfold scalarCurvature
  simp only [Fin.sum_univ_four, ricci_ss hD hF hR hd2 hs, ssMetric_inv hf0 hr0 hs,
    Matrix.diagonal_apply, ssRicci, Fin.isValue, Fin.reduceEq, reduceIte, if_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero, zero_add]
  field_simp
  ring1

/-- **When the scalar curvature vanishes the Einstein tensor *is* the Ricci tensor.**

`G_{bd} = R_{bd} − ½ R g_{bd}`, so `R = 0` collapses the trace-reversal.  This is the step
that turns `GRLab.ricci_ss` into an Einstein-tensor statement for any traceless source —
in particular for the Maxwell field of `GRLab.ReissnerNordstrom`. -/
theorem einstein_ss_of_scalarCurvature_eq_zero {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (h : scalarCurvature (ssMetric f) x = 0) (b d : Fin 4) :
    einstein (ssMetric f) x b d = ricci (ssMetric f) x b d := by
  unfold einstein
  rw [h]
  ring

end GRLab
