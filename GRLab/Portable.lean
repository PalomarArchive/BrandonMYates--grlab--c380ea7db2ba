/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.Schwarzschild
import GRLab.ReissnerNordstrom
import GRLab.Vaidya
import GRLab.FLRW
import GRLab.DeSitter

/-!
# Palomar-portable restatement

A Palomar *Challenge* statement must be Mathlib-only: it may introduce its own definitions,
but it may not depend on library-internal structures that cannot be restated in a few
hundred lines.  This file discharges that requirement **concretely** rather than by
assertion.

Below, the entire chain — partial derivative, Christoffel symbols, Riemann tensor, Ricci
tensor, and the Schwarzschild metric itself — is redefined from scratch under fresh names,
using nothing but `Mathlib`: `deriv`, `Function.update`, `Finset.sum`, `Matrix.diagonal`,
`Matrix.inv`, `Real.sin`.  Sixty lines of definitions, no structures, no typeclasses, no
`Prop`-valued bundling.

The final theorem `schwarzschild_ricci_flat_selfContained` is stated purely in those terms,
and every bridge to the `GRLab` development is closed by `rfl` — which is the proof that
the redefinitions are not merely *analogous* to the library's but **definitionally
identical** to them.
-/

namespace GRLab.Portable

open Matrix

/-! ## The self-contained definitions (Mathlib only) -/

/-- `∂_b F (x)` — derivative along the `b`-th coordinate line. -/
noncomputable def pd (b : Fin 4) (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (Function.update x b t)) (x b)

/-- `Γ^a_{bc} = ½ gᵃᵈ (∂_b g_{dc} + ∂_c g_{db} − ∂_d g_{bc})`. -/
noncomputable def Chr (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (a b c : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 4, (g x)⁻¹ a d *
    (pd b (fun y => g y d c) x + pd c (fun y => g y d b) x - pd d (fun y => g y b c) x)

/-- `R^a_{bcd} = ∂_c Γ^a_{db} − ∂_d Γ^a_{cb} + Γ^a_{ce}Γ^e_{db} − Γ^a_{de}Γ^e_{cb}`. -/
noncomputable def Rm (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (a b c d : Fin 4) : ℝ :=
  pd c (fun y => Chr g y a d b) x - pd d (fun y => Chr g y a c b) x
    + ∑ e : Fin 4, (Chr g x a c e * Chr g x e d b - Chr g x a d e * Chr g x e c b)

/-- `R_{bd} = R^a_{bad}`. -/
noncomputable def Rc (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (b d : Fin 4) : ℝ := ∑ a : Fin 4, Rm g x a b a d

/-- The Schwarzschild metric `diag(−(1−2M/r), (1−2M/r)⁻¹, r², r² sin²θ)` in coordinates
`(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`. -/
noncomputable def schwG (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 - 2 * M / x 1), (1 - 2 * M / x 1)⁻¹, (x 1) ^ 2,
    (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-! ## Definitional agreement with the `GRLab` development

Each of these is closed by `rfl`, so the restatement above is not a paraphrase: it is the
same definition. -/

theorem pd_eq (b : Fin 4) (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd b F x = GRLab.pderiv b F x := rfl

theorem Chr_eq (g : GRLab.MetricFn 4) (x : Fin 4 → ℝ) (a b c : Fin 4) :
    Chr g x a b c = GRLab.christoffel g x a b c := rfl

theorem Rm_eq (g : GRLab.MetricFn 4) (x : Fin 4 → ℝ) (a b c d : Fin 4) :
    Rm g x a b c d = GRLab.riemann g x a b c d := rfl

theorem Rc_eq (g : GRLab.MetricFn 4) (x : Fin 4 → ℝ) (b d : Fin 4) :
    Rc g x b d = GRLab.ricci g x b d := rfl

theorem schwG_eq (M : ℝ) (x : Fin 4 → ℝ) : schwG M x = GRLab.schwarzschild M x := rfl

/-! ## The Challenge statement -/

/-- **Schwarzschild is Ricci-flat — Palomar-portable form.**

Stated entirely in terms of the self-contained definitions above, which use nothing outside
Mathlib.  For `r > 2M > 0` and `sin θ ≠ 0`, every component of the Ricci tensor of the
Schwarzschild metric vanishes: the Schwarzschild exterior solves the vacuum Einstein
equations. -/
theorem schwarzschild_ricci_flat_selfContained (M : ℝ) (x : Fin 4 → ℝ)
    (hr : 0 < x 1) (hM : 2 * M < x 1) (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    Rc (schwG M) x b d = 0 := by
  have h : schwG M = GRLab.schwarzschild M := funext fun y => schwG_eq M y
  rw [h, Rc_eq]
  exact GRLab.schwarzschild_ricciFlat ⟨hr, hM, hs⟩ b d

/-! # Wave 2 — the exact solutions

Everything below is appended in the same style: self-contained Mathlib-only definitions,
`rfl` bridges proving they are definitionally the library's, and then the Challenge
statements for Schwarzschild–de Sitter, Reissner–Nordström (Einstein equation with the Maxwell stress tensor), Vaidya
(null dust), flat FLRW (the Friedmann equations) and static de Sitter.

Two more curvature definitions are needed — the scalar curvature and the Einstein tensor —
plus the Maxwell sector.  Together with `pd`/`Chr`/`Rm`/`Rc` above, the entire definitional
surface of every theorem in this file is still well under 300 lines of plain Mathlib:
`deriv`, `Function.update`, `Finset.sum`, `Matrix.diagonal`, `Matrix.of`, `Matrix.inv`,
`Real.sin`, `Real.pi`, `HasDerivAt`, `nhds`. -/

section Wave2

open Filter Topology

/-! ## Two more curvature definitions -/

/-- `R = gᵇᵈ R_{bd}`. -/
noncomputable def Sc (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ b : Fin 4, ∑ d : Fin 4, (g x)⁻¹ b d * Rc g x b d

/-- `G_{bd} = R_{bd} − ½ R g_{bd}`. -/
noncomputable def Ein (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (b d : Fin 4) : ℝ :=
  Rc g x b d - (1 / 2 : ℝ) * Sc g x * g x b d

theorem Sc_eq (g : GRLab.MetricFn 4) (x : Fin 4 → ℝ) :
    Sc g x = GRLab.scalarCurvature g x := rfl

theorem Ein_eq (g : GRLab.MetricFn 4) (x : Fin 4 → ℝ) (b d : Fin 4) :
    Ein g x b d = GRLab.einstein g x b d := rfl

/-! ## The Maxwell sector -/

/-- `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def FUp (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ μ α * (g x)⁻¹ ν β * F x α β

/-- `F_{αβ} F^{αβ}`. -/
noncomputable def FInv (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, F x α β * FUp g F x α β

/-- `F_{μα} F_ν{}^α`. -/
noncomputable def FCon (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, F x μ α * (g x)⁻¹ α β * F x ν β

/-- `T_{μν} = (1/4π)(F_{μα}F_ν{}^α − ¼ g_{μν} F_{αβ}F^{αβ})`. -/
noncomputable def Tem (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / (4 * Real.pi)) * (FCon g F x μ ν - (1 / 4 : ℝ) * g x μ ν * FInv g F x)

/-- The Faraday tensor of the Coulomb field, `F = (Q/r²) dt ∧ dr`. -/
noncomputable def coulF (Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, Q / (x 1) ^ 2, 0, 0], ![-(Q / (x 1) ^ 2), 0, 0, 0],
              ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem FUp_eq (g : GRLab.MetricFn 4) (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : FUp g F x μ ν = GRLab.faradayUp g F x μ ν := rfl

theorem FInv_eq (g : GRLab.MetricFn 4) (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : FInv g F x = GRLab.faradayInvariant g F x := rfl

theorem FCon_eq (g : GRLab.MetricFn 4) (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : FCon g F x μ ν = GRLab.faradayContract g F x μ ν := rfl

theorem Tem_eq (g : GRLab.MetricFn 4) (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : Tem g F x μ ν = GRLab.stressEM g F x μ ν := rfl

theorem coulF_eq (Q : ℝ) (x : Fin 4 → ℝ) : coulF Q x = GRLab.coulombF Q x := rfl

/-! ## The five metrics -/

/-- Schwarzschild–de Sitter, `f = 1 − 2M/r − Λr²/3`. -/
noncomputable def sdsG (M Λ : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 - 2 * M / x 1 - Λ * (x 1) ^ 2 / 3),
                    (1 - 2 * M / x 1 - Λ * (x 1) ^ 2 / 3)⁻¹,
                    (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- Reissner–Nordström, `f = 1 − 2M/r + Q²/r²`. -/
noncomputable def rnG (M Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 - 2 * M / x 1 + Q ^ 2 / (x 1) ^ 2),
                    (1 - 2 * M / x 1 + Q ^ 2 / (x 1) ^ 2)⁻¹,
                    (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- Static de Sitter, `f = 1 − r²/L²`. -/
noncomputable def dsG (L : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 - (x 1) ^ 2 / L ^ 2), (1 - (x 1) ^ 2 / L ^ 2)⁻¹,
                    (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- Ingoing Vaidya in Eddington–Finkelstein coordinates `(v, r, θ, φ)`. -/
noncomputable def vaidG (m : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-(1 - 2 * m (x 0) / x 1), 1, 0, 0],
              ![1, 0, 0, 0],
              ![0, 0, (x 1) ^ 2, 0],
              ![0, 0, 0, (x 1) ^ 2 * Real.sin (x 2) ^ 2]]

/-- Spatially flat FLRW in Cartesian comoving coordinates `(t, x, y, z)`. -/
noncomputable def flrwG (a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, (a (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2]

theorem sdsG_eq (M Λ : ℝ) (x : Fin 4 → ℝ) :
    sdsG M Λ x = GRLab.ssMetric (GRLab.sdsF M Λ) x := rfl

theorem rnG_eq (M Q : ℝ) (x : Fin 4 → ℝ) :
    rnG M Q x = GRLab.reissnerNordstrom M Q x := rfl

theorem dsG_eq (L : ℝ) (x : Fin 4 → ℝ) : dsG L x = GRLab.deSitterStatic L x := rfl

theorem vaidG_eq (m : ℝ → ℝ) (x : Fin 4 → ℝ) : vaidG m x = GRLab.vaidyaMetric m x := rfl

theorem flrwG_eq (a : ℝ → ℝ) (x : Fin 4 → ℝ) : flrwG a x = GRLab.flrwMetric a x := rfl

/-! ## The Challenge statements -/

/-- **Schwarzschild–de Sitter is an Einstein space — Palomar-portable form.**
`R_{μν} = Λ g_{μν}`: the Λ-vacuum field equations. -/
theorem schwarzschildDeSitter_einstein_space_selfContained (M Λ : ℝ) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (hF : ∀ᶠ s in nhds (x 1), 1 - 2 * M / s - Λ * s ^ 2 / 3 ≠ 0)
    (hR : ∀ᶠ s in nhds (x 1), s ≠ 0) (b d : Fin 4) :
    Rc (sdsG M Λ) x b d = Λ * sdsG M Λ x b d := by
  have h : sdsG M Λ = GRLab.ssMetric (GRLab.sdsF M Λ) := funext fun y => sdsG_eq M Λ y
  rw [h, Rc_eq]
  exact GRLab.ricci_sds hr hs hF hR b d

/-- **Reissner–Nordström satisfies the Einstein equation with the defined Maxwell stress tensor — Palomar-portable form.**

`G_{μν} = 8π T_{μν}`, where `T` is the *defined* Maxwell stress-energy tensor of the
Coulomb field `F = (Q/r²) dt ∧ dr`, with every index raised by the inverse metric.  Both
sides are built from the self-contained definitions above, so this is the whole
Einstein equation with the defined Maxwell stress tensor for the charged black hole in Mathlib-only terms; Maxwell's equations are not stated. -/
theorem reissnerNordstrom_einstein_maxwell_selfContained (M Q : ℝ) (x : Fin 4 → ℝ)
    (hr : 0 < x 1) (hf : 1 - 2 * M / x 1 + Q ^ 2 / (x 1) ^ 2 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    Ein (rnG M Q) x b d = 8 * Real.pi * Tem (rnG M Q) (coulF Q) x b d := by
  have hg : rnG M Q = GRLab.reissnerNordstrom M Q := funext fun y => rnG_eq M Q y
  have hF : coulF Q = GRLab.coulombF Q := funext fun y => coulF_eq Q y
  rw [hg, hF, Ein_eq, Tem_eq]
  exact GRLab.reissnerNordstrom_einstein_eq_maxwell ⟨hr, hf, hs⟩ b d

/-- **Reissner–Nordström has vanishing scalar curvature — Palomar-portable form.** -/
theorem reissnerNordstrom_scalarCurvature_selfContained (M Q : ℝ) (x : Fin 4 → ℝ)
    (hr : 0 < x 1) (hf : 1 - 2 * M / x 1 + Q ^ 2 / (x 1) ^ 2 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : Sc (rnG M Q) x = 0 := by
  have hg : rnG M Q = GRLab.reissnerNordstrom M Q := funext fun y => rnG_eq M Q y
  rw [hg, Sc_eq]
  exact GRLab.reissnerNordstrom_scalarCurvature_eq_zero ⟨hr, hf, hs⟩

/-- **The Vaidya Ricci tensor is rank-at-most-one null dust (rank one wherever m′(v) ≠ 0) — Palomar-portable form.**

`R_{μν} = (2 m′(v)/r²) δ^v_μ δ^v_ν` for an arbitrary once-differentiable mass function. -/
theorem vaidya_null_dust_selfContained (m m₁ : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hD : ∀ᶠ s in nhds (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in nhds (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (b d : Fin 4) :
    Rc (vaidG m) x b d
      = 2 * m₁ (x 0) / (x 1) ^ 2 * (if b = 0 then (1 : ℝ) else 0)
          * (if d = 0 then (1 : ℝ) else 0) := by
  have h : vaidG m = GRLab.vaidyaMetric m := funext fun y => vaidG_eq m y
  rw [h, Rc_eq]
  exact GRLab.ricci_vaidya_null_dust hD hR hs b d

/-- **Vaidya has vanishing scalar curvature — Palomar-portable form.**  The Ricci tensor is
null, so its trace vanishes. -/
theorem vaidya_scalarCurvature_selfContained (m m₁ : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hD : ∀ᶠ s in nhds (x 0), HasDerivAt m (m₁ s) s)
    (hR : ∀ᶠ s in nhds (x 1), s ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : Sc (vaidG m) x = 0 := by
  have h : vaidG m = GRLab.vaidyaMetric m := funext fun y => vaidG_eq m y
  rw [h, Sc_eq]
  exact GRLab.vaidya_scalarCurvature_eq_zero hD hR hs

/-- **The Friedmann equations — Palomar-portable form.**

For spatially flat FLRW with an arbitrary scale factor `a(t) ≠ 0`, the Einstein tensor is
`G_tt = 3(ȧ/a)²` and `G_ii = −(2aä + ȧ²)` for each spatial direction. -/
theorem friedmann_selfContained (a a₁ a₂ : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hD : ∀ᶠ s in nhds (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in nhds (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) :
    Ein (flrwG a) x 0 0 = 3 * (a₁ (x 0) / a (x 0)) ^ 2 ∧
      ∀ i : Fin 4, i ≠ 0 →
        Ein (flrwG a) x i i = -(2 * a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2) := by
  have h : flrwG a = GRLab.flrwMetric a := funext fun y => flrwG_eq a y
  constructor
  · rw [h, Ein_eq]
    exact GRLab.friedmann_first hD hA hd2
  · intro i hi
    rw [h, Ein_eq]
    exact GRLab.friedmann_second hD hA hd2 i hi

/-- **Static de Sitter is an Einstein space — Palomar-portable form.**
`R_{μν} = (3/L²) g_{μν}`. -/
theorem deSitterStatic_einstein_space_selfContained (L : ℝ) (x : Fin 4 → ℝ) (hL : L ≠ 0)
    (hr : 0 < x 1) (hf : 1 - (x 1) ^ 2 / L ^ 2 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (b d : Fin 4) : Rc (dsG L) x b d = 3 / L ^ 2 * dsG L x b d := by
  have h : dsG L = GRLab.deSitterStatic L := funext fun y => dsG_eq L y
  rw [h, Rc_eq]
  exact GRLab.ricci_deSitterStatic hL ⟨hr, hf, hs⟩ b d

end Wave2

end GRLab.Portable
