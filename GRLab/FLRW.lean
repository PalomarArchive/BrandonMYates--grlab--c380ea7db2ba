/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.Curvature
import GRLab.SSRicci

/-!
# Spatially flat FLRW cosmology

Coordinates are `x 0 = t`, `x 1 = x`, `x 2 = y`, `x 3 = z`, and the metric is the
spatially flat Friedmann–Lemaître–Robertson–Walker line element in Cartesian comoving
coordinates,

  `ds² = −dt² + a(t)² (dx² + dy² + dz²)`,

with signature `(−,+,+,+)` and `G = c = 1`.  As in `GRLab.StaticSpherical`, the scale
factor is carried as **three independent atoms** `a`, `a₁ = ȧ`, `a₂ = ä`, tied together
only by `HasDerivAt` hypotheses.  That is what keeps `ring` and `field_simp` from blowing
up into rational-function normalisation, and it makes the result reusable for every
matter content (dust, radiation, Λ, stiff fluid) without redoing any calculus.

## The computation

| object | value |
|---|---|
| `Γ^t_{xx} = Γ^t_{yy} = Γ^t_{zz}` | `a ȧ` |
| `Γ^x_{tx} = Γ^y_{ty} = Γ^z_{tz}` (and their transposes) | `ȧ/a` |
| `R_tt` | `−3 ä/a` |
| `R_xx = R_yy = R_zz` | `a ä + 2 ȧ²` |
| `R` | `6 ä/a + 6 (ȧ/a)²` |
| `G_tt` | `3 (ȧ/a)²` |
| `G_xx = G_yy = G_zz` | `−(2 a ä + ȧ²)` |

The last two lines are the **Friedmann equations in Einstein-tensor form** — coupling to
a perfect fluid via `G_{μν} = 8π T_{μν}` turns `G_tt` into `H² = 8πρ/3` and `G_ii` into
the pressure equation.  They are the physics content of this file
(`GRLab.friedmann_first`, `GRLab.friedmann_second`).

## Oracle

Every value above was fixed **before** any Lean proof was attempted, by an independent
sympy implementation of the exact index formulas of `GRLab.Curvature`, cross-checked
against the author's own computer-algebra suite (flat FRW) through the
chart-independent mixed Einstein tensor `G^μ_ν` (comoving spherical vs. comoving
Cartesian): all sixteen components agree and the scalar-curvature residual is exactly `0`.
`README.md` describes the corresponding static-spherical cross-check.
-/

namespace GRLab

open Matrix Filter Topology

/-! ### The metric, its inverse and its determinant -/

/-- Spatially flat FLRW in Cartesian comoving coordinates:
`ds² = −dt² + a(t)²(dx² + dy² + dz²)`, coordinates `(t, x, y, z)`. -/
noncomputable def flrwMetric (a : ℝ → ℝ) : MetricFn 4 := fun x =>
  Matrix.diagonal ![-1, (a (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2]

/-- Componentwise form of the FLRW metric. -/
theorem flrwMetric_apply (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    flrwMetric a x i j =
      if i = j then ![-1, (a (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2] i else 0 := by
  simp [flrwMetric, Matrix.diagonal_apply]

/-- A diagonal metric is symmetric. -/
theorem flrwMetric_isSymm (a : ℝ → ℝ) : IsSymmetricMetric (flrwMetric a) := by
  intro y i j
  rcases eq_or_ne i j with h | h
  · rw [h]
  · rw [flrwMetric_apply, flrwMetric_apply, if_neg h, if_neg h.symm]

/-- The inverse metric `diag(−1, 1/a², 1/a², 1/a²)`. -/
theorem flrwMetric_inv {a : ℝ → ℝ} {x : Fin 4 → ℝ} (ha : a (x 0) ≠ 0) :
    (flrwMetric a x)⁻¹ = Matrix.diagonal
      ![-1, ((a (x 0)) ^ 2)⁻¹, ((a (x 0)) ^ 2)⁻¹, ((a (x 0)) ^ 2)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [flrwMetric, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

/-- The determinant of the flat FLRW metric is `−a⁶`. -/
theorem flrwMetric_det {a : ℝ → ℝ} {x : Fin 4 → ℝ} :
    (flrwMetric a x).det = -((a (x 0)) ^ 6) := by
  rw [flrwMetric, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The chart is nondegenerate wherever the scale factor is nonzero. -/
theorem flrwMetric_isUnit_det {a : ℝ → ℝ} {x : Fin 4 → ℝ} (ha : a (x 0) ≠ 0) :
    IsUnit (flrwMetric a x).det := by
  rw [flrwMetric_det]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 6 ha))

/-! ### The tables

`flrwGamma` is indexed `[a][b][c]` meaning `Γ^a_{bc}`, matching `GRLab.ssGamma`;
`flrwDGammaT` is `∂_t Γ` in the same layout; `flrwDMetric` is indexed `[b][d][c]`
meaning `∂_b g_{dc}`, matching `GRLab.ssDMetric`.
-/

/-- The region where the chart is nondegenerate: `a(t) ≠ 0`. -/
def FLRWGood (a a₁ : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {y | a (y 0) ≠ 0 ∧ HasDerivAt a (a₁ (y 0)) (y 0)}

/-- **The Christoffel table** for spatially flat FLRW, `flrwGamma a a₁ x c d e = Γ^c_{de}`.

Nonzero entries (all others vanish):

| symbol | value |
|---|---|
| `Γ^t_{xx} = Γ^t_{yy} = Γ^t_{zz}` | `a ȧ` |
| `Γ^x_{tx} = Γ^x_{xt}` | `ȧ/a` |
| `Γ^y_{ty} = Γ^y_{yt}` | `ȧ/a` |
| `Γ^z_{tz} = Γ^z_{zt}` | `ȧ/a` |
-/
noncomputable def flrwGamma (a a₁ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ -- c = 0  (t)
     ![![0, 0, 0, 0],
       ![0, a (x 0) * a₁ (x 0), 0, 0],
       ![0, 0, a (x 0) * a₁ (x 0), 0],
       ![0, 0, 0, a (x 0) * a₁ (x 0)]],
     -- c = 1  (x)
     ![![0, a₁ (x 0) / a (x 0), 0, 0],
       ![a₁ (x 0) / a (x 0), 0, 0, 0],
       ![0, 0, 0, 0],
       ![0, 0, 0, 0]],
     -- c = 2  (y)
     ![![0, 0, a₁ (x 0) / a (x 0), 0],
       ![0, 0, 0, 0],
       ![a₁ (x 0) / a (x 0), 0, 0, 0],
       ![0, 0, 0, 0]],
     -- c = 3  (z)
     ![![0, 0, 0, a₁ (x 0) / a (x 0)],
       ![0, 0, 0, 0],
       ![0, 0, 0, 0],
       ![a₁ (x 0) / a (x 0), 0, 0, 0]]]

/-- `∂_t Γ`, indexed `[c][d][e]`.  Nonzero entries: `∂_t Γ^t_{ii} = a ä + ȧ²` and
`∂_t Γ^i_{ti} = ∂_t Γ^i_{it} = (a ä − ȧ²)/a²` for each spatial `i`. -/
noncomputable def flrwDGammaT (a a₁ a₂ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ -- c = 0  (t)
     ![![0, 0, 0, 0],
       ![0, a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2, 0, 0],
       ![0, 0, a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2, 0],
       ![0, 0, 0, a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2]],
     -- c = 1  (x)
     ![![0, (a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2, 0, 0],
       ![(a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2, 0, 0, 0],
       ![0, 0, 0, 0],
       ![0, 0, 0, 0]],
     -- c = 2  (y)
     ![![0, 0, (a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2, 0],
       ![0, 0, 0, 0],
       ![(a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2, 0, 0, 0],
       ![0, 0, 0, 0]],
     -- c = 3  (z)
     ![![0, 0, 0, (a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2],
       ![0, 0, 0, 0],
       ![0, 0, 0, 0],
       ![(a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2, 0, 0, 0]]]

/-- `∂_b g_{dc}` table.  The only nonzero entries are `∂_t g_{xx} = ∂_t g_{yy}
= ∂_t g_{zz} = 2 a ȧ`. -/
noncomputable def flrwDMetric (a a₁ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![ -- b = 0  (∂_t)
     ![![0, 0, 0, 0],
       ![0, 2 * a (x 0) * a₁ (x 0), 0, 0],
       ![0, 0, 2 * a (x 0) * a₁ (x 0), 0],
       ![0, 0, 0, 2 * a (x 0) * a₁ (x 0)]],
     ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
     ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
     ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- **The Ricci tensor of flat FLRW.**  Diagonal for every scale factor:
`R_tt = −3 ä/a`, `R_ii = a ä + 2 ȧ²`. -/
noncomputable def flrwRicci (a a₁ a₂ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-(3 * a₂ (x 0) / a (x 0)), 0, 0, 0],
    ![0, a (x 0) * a₂ (x 0) + 2 * a₁ (x 0) ^ 2, 0, 0],
    ![0, 0, a (x 0) * a₂ (x 0) + 2 * a₁ (x 0) ^ 2, 0],
    ![0, 0, 0, a (x 0) * a₂ (x 0) + 2 * a₁ (x 0) ^ 2]]

/-- **The Einstein tensor of flat FLRW** — the Friedmann equations:
`G_tt = 3 (ȧ/a)²`, `G_ii = −(2 a ä + ȧ²)`. -/
noncomputable def flrwEinstein (a a₁ a₂ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![3 * (a₁ (x 0) / a (x 0)) ^ 2, 0, 0, 0],
    ![0, -(2 * a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2), 0, 0],
    ![0, 0, -(2 * a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2), 0],
    ![0, 0, 0, -(2 * a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2)]]

/-! ### Metric partial derivatives

`flrwMetric` is a total function given by a closed formula, so every coordinate section of
every component is a globally defined one-variable function and the global evaluation rule
`pderiv_eq_of_hasDerivAt'` applies.  The only analytic input is one `HasDerivAt` fact about
the scale factor; no nondegeneracy is needed here, since the metric itself contains no
reciprocal of `a`. -/

section Sections

variable {a a₁ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- `∂_t (a²) = 2 a ȧ`. -/
private lemma flrw_dsq_t (hd : HasDerivAt a (a₁ (x 0)) (x 0)) :
    pderiv 0 (fun y => (a (y 0)) ^ 2) x = 2 * a (x 0) * a₁ (x 0) := by
  refine pderiv_eq_of_hasDerivAt' (φ := fun t => (a t) ^ 2) (fun _ => by simp) ?_
  refine (hd.fun_pow 2).congr_deriv ?_
  push_cast
  ring

private lemma flrw_dsq_1 : pderiv 1 (fun y => (a (y 0)) ^ 2) x = 0 :=
  pderiv_of_ne (by decide) (fun s => (a s) ^ 2) x

private lemma flrw_dsq_2 : pderiv 2 (fun y => (a (y 0)) ^ 2) x = 0 :=
  pderiv_of_ne (by decide) (fun s => (a s) ^ 2) x

private lemma flrw_dsq_3 : pderiv 3 (fun y => (a (y 0)) ^ 2) x = 0 :=
  pderiv_of_ne (by decide) (fun s => (a s) ^ 2) x

end Sections

/-- **All sixty-four first partial derivatives of the flat FLRW metric.**
`∂_b g_{dc} = flrwDMetric a a₁ x b d c`, for any scale factor differentiable at `t = x 0`. -/
theorem pderiv_flrwMetric {a a₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt a (a₁ (x 0)) (x 0)) (b d c : Fin 4) :
    pderiv b (fun y => flrwMetric a y d c) x = flrwDMetric a a₁ x b d c := by
  fin_cases b <;> fin_cases d <;> fin_cases c <;>
    simp only [flrwDMetric, flrwMetric_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      reduceIte, Fin.reduceEq, if_false, pderiv_const,
      flrw_dsq_t hd, flrw_dsq_1, flrw_dsq_2, flrw_dsq_3]

/-- **The Christoffel symbols of the spatially flat FLRW metric.**

`christoffel (flrwMetric a) x = flrwGamma a a₁ x` wherever `a(t) ≠ 0`.  The only analytic
input is one `HasDerivAt` fact about the scale factor; everything else is finite linear
algebra over `Fin 4`. -/
theorem christoffel_flrw {a a₁ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd : HasDerivAt a (a₁ (x 0)) (x 0)) (ha : a (x 0) ≠ 0) (c d e : Fin 4) :
    christoffel (flrwMetric a) x c d e = flrwGamma a a₁ x c d e := by
  unfold christoffel
  rw [flrwMetric_inv ha]
  simp only [Fin.sum_univ_four, pderiv_flrwMetric hd, Matrix.diagonal_apply]
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    simp only [flrwGamma, flrwDMetric, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false] <;>
    field_simp <;>
    ring

/-! ### Derivatives of the Christoffel table

`flrwGamma a a₁ y c d e` reads `y` only through `y 0 = t`, so all three spatial partials
vanish identically and a single `∂_t` table suffices. -/

section DGamma

variable {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- `d/dt (a ȧ) = a ä + ȧ²`. -/
private lemma hasDerivAt_scaleProd (hd1 : HasDerivAt a (a₁ (x 0)) (x 0))
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) :
    HasDerivAt (fun t => a t * a₁ t) (a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2) (x 0) :=
  (hd1.fun_mul hd2).congr_deriv (by ring)

/-- `d/dt (ȧ/a) = (a ä − ȧ²)/a²` — the derivative of the Hubble rate. -/
private lemma hasDerivAt_hubble (hd1 : HasDerivAt a (a₁ (x 0)) (x 0))
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) (ha : a (x 0) ≠ 0) :
    HasDerivAt (fun t => a₁ t / a t)
      ((a (x 0) * a₂ (x 0) - a₁ (x 0) ^ 2) / a (x 0) ^ 2) (x 0) :=
  (hd2.fun_div hd1 ha).congr_deriv (by ring)

end DGamma

/-- **The chart is spatially homogeneous**: no Christoffel symbol depends on `x`, `y` or `z`. -/
theorem pderiv_flrwGamma_space (a a₁ : ℝ → ℝ) (x : Fin 4 → ℝ) (b : Fin 4) (hb : b ≠ 0)
    (c d e : Fin 4) : pderiv b (fun y => flrwGamma a a₁ y c d e) x = 0 := by
  have h0 : (0 : Fin 4) ≠ b := hb.symm
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    simp only [flrwGamma, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_of_ne h0 (fun s => a s * a₁ s) x
    | exact pderiv_of_ne h0 (fun s => a₁ s / a s) x

/-- **`∂_t Γ^c_{de} = flrwDGammaT`**, all 64 components at once. -/
theorem pderiv_flrwGamma_t {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hd1 : HasDerivAt a (a₁ (x 0)) (x 0)) (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0))
    (ha : a (x 0) ≠ 0) (c d e : Fin 4) :
    pderiv 0 (fun y => flrwGamma a a₁ y c d e) x = flrwDGammaT a a₁ a₂ x c d e := by
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    simp only [flrwGamma, flrwDGammaT, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pderiv_const]
  all_goals first
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hasDerivAt_scaleProd hd1 hd2)
    | exact pderiv_eq_of_hasDerivAt' (fun _ => by simp) (hasDerivAt_hubble hd1 hd2 ha)

/-! ### Neighbourhood plumbing

Differentiating a Christoffel symbol needs the Christoffel *table* to be valid on a whole
neighbourhood, not just at the point, because the table involves `1/a`.  `FLRWGood` is the
set where it is valid, and these two lemmas move the coordinate line into it. -/

section Good

variable {a a₁ : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- Along any spatial direction nothing that `FLRWGood` constrains moves, so the good set
is entered trivially. -/
lemma eventually_flrwGood_space (b : Fin 4) (h0 : (0 : Fin 4) ≠ b)
    (hx : x ∈ FLRWGood a a₁) : ∀ᶠ s in 𝓝 (x b), coordLine x b s ∈ FLRWGood a a₁ := by
  filter_upwards with _
  simpa only [FLRWGood, Set.mem_setOf_eq, coordLine_of_ne h0] using hx

/-- Along the time direction. -/
lemma eventually_flrwGood_time (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0) :
    ∀ᶠ s in 𝓝 (x 0), coordLine x 0 s ∈ FLRWGood a a₁ := by
  filter_upwards [hD, hA] with s hs1 hs2
  refine ⟨?_, ?_⟩ <;> simp only [coordLine_same]
  · exact hs2
  · exact hs1

/-- Convenience: a differentiable, locally nonvanishing scale factor is eventually
nonzero — the analytic side condition of every theorem below, from a pointwise one. -/
theorem eventually_ne_zero_of_hasDerivAt {a a₁ : ℝ → ℝ} {t : ℝ}
    (hd : HasDerivAt a (a₁ t) t) (ha : a t ≠ 0) : ∀ᶠ s in 𝓝 t, a s ≠ 0 :=
  hd.continuousAt.eventually_ne ha

end Good

/-! ### The sixteen Ricci components

Each component is its own declaration.  That is not cosmetic: proving all sixteen inside a
single `fin_cases b <;> fin_cases d <;> …` chain makes them share one heartbeat budget and
times out, whereas as separate declarations the whole set elaborates quickly.
See the trap notes in `README.md`. -/

section Components

variable {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
  (hp1 : ∀ c d e, pderiv 1 (fun y => flrwGamma a a₁ y c d e) x = 0)
  (hp2 : ∀ c d e, pderiv 2 (fun y => flrwGamma a a₁ y c d e) x = 0)
  (hp3 : ∀ c d e, pderiv 3 (fun y => flrwGamma a a₁ y c d e) x = 0)
  (hpt : ∀ c d e, pderiv 0 (fun y => flrwGamma a a₁ y c d e) x = flrwDGammaT a a₁ a₂ x c d e)
  (hg : ∀ c d e, christoffel (flrwMetric a) x c d e = flrwGamma a a₁ x c d e)
  (hb : ∀ (b c d e : Fin 4), pderiv b (fun y => christoffel (flrwMetric a) y c d e) x
          = pderiv b (fun y => flrwGamma a a₁ y c d e) x)
  (ha0 : a (x 0) ≠ 0)

include hp1 hp2 hp3 hpt hg hb ha0

private theorem ricci_flrw_00 : ricci (flrwMetric a) x 0 0 = flrwRicci a a₁ a₂ x 0 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_01 : ricci (flrwMetric a) x 0 1 = flrwRicci a a₁ a₂ x 0 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_02 : ricci (flrwMetric a) x 0 2 = flrwRicci a a₁ a₂ x 0 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_03 : ricci (flrwMetric a) x 0 3 = flrwRicci a a₁ a₂ x 0 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_10 : ricci (flrwMetric a) x 1 0 = flrwRicci a a₁ a₂ x 1 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_11 : ricci (flrwMetric a) x 1 1 = flrwRicci a a₁ a₂ x 1 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_12 : ricci (flrwMetric a) x 1 2 = flrwRicci a a₁ a₂ x 1 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_13 : ricci (flrwMetric a) x 1 3 = flrwRicci a a₁ a₂ x 1 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_20 : ricci (flrwMetric a) x 2 0 = flrwRicci a a₁ a₂ x 2 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_21 : ricci (flrwMetric a) x 2 1 = flrwRicci a a₁ a₂ x 2 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_22 : ricci (flrwMetric a) x 2 2 = flrwRicci a a₁ a₂ x 2 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_23 : ricci (flrwMetric a) x 2 3 = flrwRicci a a₁ a₂ x 2 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_30 : ricci (flrwMetric a) x 3 0 = flrwRicci a a₁ a₂ x 3 0 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_31 : ricci (flrwMetric a) x 3 1 = flrwRicci a a₁ a₂ x 3 1 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_32 : ricci (flrwMetric a) x 3 2 = flrwRicci a a₁ a₂ x 3 2 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

private theorem ricci_flrw_33 : ricci (flrwMetric a) x 3 3 = flrwRicci a a₁ a₂ x 3 3 := by
  simp only [ricci, riemann, Fin.sum_univ_four, hb, hp1, hp2, hp3, hpt, hg]
  simp only [flrwGamma, flrwDGammaT, flrwRicci, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  field_simp
  ring

end Components

/-! ### Ricci, scalar curvature and the Friedmann equations -/

/-- **The Ricci tensor of spatially flat FLRW**, for an arbitrary scale factor:

  `R_tt = −3 ä/a`,   `R_xx = R_yy = R_zz = a ä + 2 ȧ²`,

with every off-diagonal component vanishing. -/
theorem ricci_flrw {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) (b d : Fin 4) :
    ricci (flrwMetric a) x b d = flrwRicci a a₁ a₂ x b d := by
  have hx : x ∈ FLRWGood a a₁ := ⟨hA.self_of_nhds, hD.self_of_nhds⟩
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hg : ∀ c d e, christoffel (flrwMetric a) x c d e = flrwGamma a a₁ x c d e :=
    fun c d e => christoffel_flrw hx.2 ha0 c d e
  have hb : ∀ (b c d e : Fin 4), pderiv b (fun y => christoffel (flrwMetric a) y c d e) x
      = pderiv b (fun y => flrwGamma a a₁ y c d e) x := by
    intro b c d e
    fin_cases b
    · exact pderiv_congr_of_mem (eventually_flrwGood_time hD hA)
        (fun y hy => christoffel_flrw hy.2 hy.1 c d e)
    · exact pderiv_congr_of_mem (eventually_flrwGood_space 1 (by decide) hx)
        (fun y hy => christoffel_flrw hy.2 hy.1 c d e)
    · exact pderiv_congr_of_mem (eventually_flrwGood_space 2 (by decide) hx)
        (fun y hy => christoffel_flrw hy.2 hy.1 c d e)
    · exact pderiv_congr_of_mem (eventually_flrwGood_space 3 (by decide) hx)
        (fun y hy => christoffel_flrw hy.2 hy.1 c d e)
  have hp1 : ∀ c d e, pderiv 1 (fun y => flrwGamma a a₁ y c d e) x = 0 :=
    fun c d e => pderiv_flrwGamma_space a a₁ x 1 (by decide) c d e
  have hp2 : ∀ c d e, pderiv 2 (fun y => flrwGamma a a₁ y c d e) x = 0 :=
    fun c d e => pderiv_flrwGamma_space a a₁ x 2 (by decide) c d e
  have hp3 : ∀ c d e, pderiv 3 (fun y => flrwGamma a a₁ y c d e) x = 0 :=
    fun c d e => pderiv_flrwGamma_space a a₁ x 3 (by decide) c d e
  have hpt : ∀ c d e, pderiv 0 (fun y => flrwGamma a a₁ y c d e) x
      = flrwDGammaT a a₁ a₂ x c d e :=
    fun c d e => pderiv_flrwGamma_t hx.2 hd2 ha0 c d e
  fin_cases b <;> fin_cases d
  · exact ricci_flrw_00 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_01 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_02 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_03 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_10 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_11 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_12 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_13 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_20 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_21 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_22 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_23 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_30 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_31 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_32 hp1 hp2 hp3 hpt hg hb ha0
  · exact ricci_flrw_33 hp1 hp2 hp3 hpt hg hb ha0

/-- **The scalar curvature of spatially flat FLRW**: `R = 6 ä/a + 6 (ȧ/a)²`. -/
theorem scalarCurvature_flrw {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) :
    scalarCurvature (flrwMetric a) x
      = 6 * a₂ (x 0) / a (x 0) + 6 * (a₁ (x 0) / a (x 0)) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hA.self_of_nhds
  unfold scalarCurvature
  rw [flrwMetric_inv ha0]
  simp only [Fin.sum_univ_four, ricci_flrw hD hA hd2, Matrix.diagonal_apply, flrwRicci,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte,
    Fin.reduceEq, if_false]
  field_simp
  ring

/-- **The Einstein tensor of spatially flat FLRW — the Friedmann equations.**

`G_tt = 3 (ȧ/a)²` and `G_xx = G_yy = G_zz = −(2 a ä + ȧ²)`, all off-diagonal components
zero.  This is derived from `ricci_flrw` and `scalarCurvature_flrw` by pure algebra, not
by a second curvature computation. -/
theorem einstein_flrw {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) (b d : Fin 4) :
    einstein (flrwMetric a) x b d = flrwEinstein a a₁ a₂ x b d := by
  have ha0 : a (x 0) ≠ 0 := hA.self_of_nhds
  unfold einstein
  rw [scalarCurvature_flrw hD hA hd2, ricci_flrw hD hA hd2, flrwMetric_apply]
  fin_cases b <;> fin_cases d <;>
    simp only [flrwRicci, flrwEinstein, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reduceIte, Fin.reduceEq,
      if_false] <;>
    field_simp <;>
    ring

/-- **First Friedmann equation** (Einstein-tensor form): `G_tt = 3 (ȧ/a)²`.
Coupled to a perfect fluid by `G_{μν} = 8π T_{μν}` this is `H² = 8πρ/3`. -/
theorem friedmann_first {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) :
    einstein (flrwMetric a) x 0 0 = 3 * (a₁ (x 0) / a (x 0)) ^ 2 := by
  rw [einstein_flrw hD hA hd2 0 0]
  simp [flrwEinstein]

/-- **Second Friedmann equation** (Einstein-tensor form):
`G_ii = −(2 a ä + ȧ²)` for each spatial `i`. -/
theorem friedmann_second {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) (i : Fin 4) (hi : i ≠ 0) :
    einstein (flrwMetric a) x i i = -(2 * a (x 0) * a₂ (x 0) + a₁ (x 0) ^ 2) := by
  rw [einstein_flrw hD hA hd2 i i]
  fin_cases i
  · simp at hi
  · simp [flrwEinstein]
  · simp [flrwEinstein]
  · simp [flrwEinstein]

/-- Off-diagonal components of the Einstein tensor vanish: flat FLRW sources only a
perfect fluid, with no momentum flux and no anisotropic stress. -/
theorem einstein_flrw_offDiag {a a₁ a₂ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hD : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s)
    (hA : ∀ᶠ s in 𝓝 (x 0), a s ≠ 0)
    (hd2 : HasDerivAt a₁ (a₂ (x 0)) (x 0)) (b d : Fin 4) (h : b ≠ d) :
    einstein (flrwMetric a) x b d = 0 := by
  rw [einstein_flrw hD hA hd2 b d]
  fin_cases b <;> fin_cases d <;>
    simp only [flrwEinstein, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | rfl
      | simp at h

end GRLab
