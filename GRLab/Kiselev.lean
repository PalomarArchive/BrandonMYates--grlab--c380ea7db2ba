/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.
-/
import GRLab.SSRicci
import GRLab.Lapse

/-!
# The Kiselev metric: a black hole surrounded by quintessence

Kiselev's static spherically symmetric solution puts a black hole of mass `M` inside an
anisotropic fluid ("quintessence") of equation-of-state parameter `w`:

  `ds² = −f dt² + f⁻¹ dr² + r² dΩ²`,   `f(r) = 1 − 2M/r − c r^{−(3w+1)}`,

with `c` the quintessence normalisation.  The exponent is a *real* number, so `s ^ p` here
is `Real.rpow` and every statement is restricted to `0 < r` — which is no loss, since the
Kiselev chart lives on `r > 0` anyway.

Differentiating,

  `f′  =  2M/r² + c(3w+1) r^{−(3w+2)}`,
  `f″  = −4M/r³ − c(3w+1)(3w+2) r^{−(3w+3)}`,

so the two scalars that `GRLab.ricci_ss` reduces the Ricci tensor to are

  `A := 1 − f − r f′ = −3wc · r^{−(3w+1)}`            (`R_θθ = A`, `R_φφ = A sin²θ`)
  `B := f″/2 + f′/r = −(3/2) w c (3w+1) · r^{−(3w+3)}` (`R_tt = f B`, `R_rr = −B/f`)

and the Ricci scalar is `R = 2A/r² − 2B = 3wc(3w−1) · r^{−(3w+3)}`.

### Degeneration checks (all three are visible in the formulas above)

| `w`    | fluid     | `A`          | `B`     | `R`   | metric                                  |
| ------ | --------- | ------------ | ------- | ----- | --------------------------------------- |
| `0`    | dust      | `0`          | `0`     | `0`   | Schwarzschild (the `c/r` term is a mass shift, `M ↦ M + c/2`) |
| `1/3`  | radiation | `−c/r²`      | `−c/r⁴` | `0`   | Reissner–Nordström with `Q² = −c` — traceless electrovac |
| `−1`   | vacuum    | `3c r²`      | `−3c`   | `12c` | Schwarzschild–de Sitter with `Λ = 3c`   |

The `w = 0` row is proved below as `GRLab.kiselev_ricciFlat_of_w_eq_zero`.  The other two
rows are read off `GRLab.kiselevLapse_areal` / `GRLab.kiselevLapse_radial` by substituting
the value of `w` and comparing with `GRLab.rnLapse_areal` / `GRLab.sdsLapse_areal` in
`GRLab.Lapse`.

### Oracle

The four bracket values were fixed *before* any proof was attempted by an independent
sympy computation of `Γ`, `Riemann` and `Ric` for this chart, cross-checked against
the author's own computer-algebra suite; the static-spherical
bracket section of that run reports, verbatim,
`A = -3*c*w/(r*r**(3*w))`, `B = 3*c*r**(-3*w - 3)*w*(-3*w - 1)/2`,
`R = 3*c*r**(-3*w - 3)*w*(3*w - 1)`, in agreement with the statements below.
-/

namespace GRLab

open Matrix Filter Topology

/-! ### The lapse and its two derivatives -/

/-- The Kiselev lapse `f(r) = 1 − 2M/r − c r^{−(3w+1)}`.  The exponent is real, so the
power is `Real.rpow`. -/
noncomputable def kiselevF (M c w : ℝ) : ℝ → ℝ :=
  fun s => 1 - 2 * M / s - c * s ^ (-(3 * w + 1))

/-- `f′(r) = 2M/r² + c(3w+1) r^{−(3w+2)}`. -/
noncomputable def kiselevF₁ (M c w : ℝ) : ℝ → ℝ :=
  fun s => 2 * M / s ^ 2 + c * (3 * w + 1) * s ^ (-(3 * w + 2))

/-- `f″(r) = −4M/r³ − c(3w+1)(3w+2) r^{−(3w+3)}`. -/
noncomputable def kiselevF₂ (M c w : ℝ) : ℝ → ℝ :=
  fun s => -(4 * M / s ^ 3) - c * (3 * w + 1) * (3 * w + 2) * s ^ (-(3 * w + 3))

/-- The Kiselev metric: a black hole surrounded by quintessence of equation of state `w`. -/
noncomputable def kiselev (M c w : ℝ) : MetricFn 4 := ssMetric (kiselevF M c w)

/-- `kiselev` is a static spherically symmetric chart, hence symmetric. -/
theorem kiselev_isSymm (M c w : ℝ) : IsSymmetricMetric (kiselev M c w) :=
  ssMetric_isSymm _

/-! ### Calculus

Both derivatives split as (a Schwarzschild piece, already done in `GRLab.Lapse`) plus (a
constant times an `rpow`).  The only real work is that `Real.hasDerivAt_rpow_const` returns
the exponent as `p - 1`, which is equal to the wanted exponent only *as a real number*, not
syntactically; a `rw [show … by ring]` fixes it before the combinators are applied. -/

/-- **`f′` for the Kiselev lapse.** -/
theorem hasDerivAt_kiselevF (M c w : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (kiselevF M c w) (kiselevF₁ M c w r) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h2 : HasDerivAt (fun s : ℝ => c * s ^ (-(3 * w + 1)))
      (c * (-(3 * w + 1) * r ^ (-(3 * w + 1) - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr0)).const_mul c
  rw [show (-(3 * w + 1) - 1 : ℝ) = -(3 * w + 2) by ring] at h2
  show HasDerivAt (fun s : ℝ => 1 - 2 * M / s - c * s ^ (-(3 * w + 1)))
    (kiselevF₁ M c w r) r
  refine ((hasDerivAt_schwLapse M hr0).fun_sub h2).congr_deriv ?_
  show 2 * M / r ^ 2 - c * (-(3 * w + 1) * r ^ (-(3 * w + 2)))
      = 2 * M / r ^ 2 + c * (3 * w + 1) * r ^ (-(3 * w + 2))
  ring1

/-- **`f″` for the Kiselev lapse.** -/
theorem hasDerivAt_kiselevF' (M c w : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (kiselevF₁ M c w) (kiselevF₂ M c w r) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h2 : HasDerivAt (fun s : ℝ => c * (3 * w + 1) * s ^ (-(3 * w + 2)))
      (c * (3 * w + 1) * (-(3 * w + 2) * r ^ (-(3 * w + 2) - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr0)).const_mul (c * (3 * w + 1))
  rw [show (-(3 * w + 2) - 1 : ℝ) = -(3 * w + 3) by ring] at h2
  show HasDerivAt (fun s : ℝ => 2 * M / s ^ 2 + c * (3 * w + 1) * s ^ (-(3 * w + 2)))
    (kiselevF₂ M c w r) r
  refine ((hasDerivAt_schwLapse' M hr0).fun_add h2).congr_deriv ?_
  show -(4 * M / r ^ 3) + c * (3 * w + 1) * (-(3 * w + 2) * r ^ (-(3 * w + 3)))
      = -(4 * M / r ^ 3) - c * (3 * w + 1) * (3 * w + 2) * r ^ (-(3 * w + 3))
  ring1

/-! ### The two Ricci brackets

The exponent bookkeeping is done once, by reducing every `rpow` in the goal to a single
common power; after that `r ^ p` is an atom and `field_simp` / `ring1` finish. -/

/-- The angular bracket: `1 − f − r f′ = −3wc r^{−(3w+1)}`.

It vanishes exactly when `w = 0` or `c = 0`: for dust the quintessence term `c/r` is
indistinguishable from a shift of the mass. -/
theorem kiselevLapse_areal (M c w : ℝ) {r : ℝ} (hr : 0 < r) :
    1 - kiselevF M c w r - r * kiselevF₁ M c w r
      = -(3 * w * c * r ^ (-(3 * w + 1))) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have key : r ^ (-(3 * w + 2) : ℝ) = r ^ (-(3 * w + 1) : ℝ) / r := by
    rw [show (-(3 * w + 2) : ℝ) = -(3 * w + 1) - 1 by ring, Real.rpow_sub hr, Real.rpow_one]
  show 1 - (1 - 2 * M / r - c * r ^ (-(3 * w + 1)))
      - r * (2 * M / r ^ 2 + c * (3 * w + 1) * r ^ (-(3 * w + 2)))
      = -(3 * w * c * r ^ (-(3 * w + 1)))
  rw [key]
  field_simp
  ring1

/-- The radial bracket: `f″/2 + f′/r = −(3/2) w c (3w+1) r^{−(3w+3)}`. -/
theorem kiselevLapse_radial (M c w : ℝ) {r : ℝ} (hr : 0 < r) :
    kiselevF₂ M c w r / 2 + kiselevF₁ M c w r / r
      = -(3 * w * c * (3 * w + 1) / 2 * r ^ (-(3 * w + 3))) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have key : r ^ (-(3 * w + 2) : ℝ) = r ^ (-(3 * w + 3) : ℝ) * r := by
    rw [show (-(3 * w + 2) : ℝ) = -(3 * w + 3) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  show (-(4 * M / r ^ 3) - c * (3 * w + 1) * (3 * w + 2) * r ^ (-(3 * w + 3))) / 2
      + (2 * M / r ^ 2 + c * (3 * w + 1) * r ^ (-(3 * w + 2))) / r
      = -(3 * w * c * (3 * w + 1) / 2 * r ^ (-(3 * w + 3)))
  rw [key]
  field_simp
  ring1

/-! ### The Ricci tensor -/

/-- **The Ricci tensor of the Kiselev metric**, for arbitrary `M`, `c`, `w`.

A pure instantiation of `GRLab.ricci_ss`: the calculus hypotheses are supplied by
`hasDerivAt_kiselevF` / `hasDerivAt_kiselevF'`, and `0 < x 1` gives the whole punctured
neighbourhood on which the chart is nondegenerate. -/
theorem ricci_kiselev {M c w : ℝ} {x : Fin 4 → ℝ} (hr : 0 < x 1)
    (hs : Real.sin (x 2) ≠ 0)
    (hF : ∀ᶠ s in 𝓝 (x 1), kiselevF M c w s ≠ 0) (b d : Fin 4) :
    ricci (kiselev M c w) x b d
      = ssRicci (kiselevF M c w) (kiselevF₁ M c w) (kiselevF₂ M c w) x b d := by
  have hpos : ∀ᶠ s in 𝓝 (x 1), 0 < s := eventually_gt_nhds hr
  have hR : ∀ᶠ s in 𝓝 (x 1), s ≠ 0 := hpos.mono fun s h => ne_of_gt h
  have hD : ∀ᶠ s in 𝓝 (x 1), HasDerivAt (kiselevF M c w) (kiselevF₁ M c w s) s :=
    hpos.mono fun s h => hasDerivAt_kiselevF M c w h
  have hd2 : HasDerivAt (kiselevF₁ M c w) (kiselevF₂ M c w (x 1)) (x 1) :=
    hasDerivAt_kiselevF' M c w hr
  show ricci (ssMetric (kiselevF M c w)) x b d = _
  exact ricci_ss hD hF hR hd2 hs b d

/-- Explicit `θθ` component: `R_θθ = −3wc r^{−(3w+1)}`.

At `w = 1/3` this reads `R_θθ = −c/r²`, which is `GRLab.rnLapse_areal`'s `Q²/r²` under
`Q² = −c`; at `w = −1` it reads `R_θθ = 3c r²`, which is `GRLab.sdsLapse_areal`'s `Λ r²`
under `Λ = 3c`.  The point of stating it is that it is **nonzero** whenever `w ≠ 0` and
`c ≠ 0`: quintessence really does curve the metric, and `GRLab.ricci` sees it. -/
theorem ricci_kiselev_thetaTheta {M c w : ℝ} {x : Fin 4 → ℝ} (hr : 0 < x 1)
    (hs : Real.sin (x 2) ≠ 0)
    (hF : ∀ᶠ s in 𝓝 (x 1), kiselevF M c w s ≠ 0) :
    ricci (kiselev M c w) x 2 2 = -(3 * w * c * (x 1) ^ (-(3 * w + 1))) := by
  rw [ricci_kiselev hr hs hF 2 2]
  simp only [ssRicci, Matrix.cons_val, Fin.isValue]
  exact kiselevLapse_areal M c w hr

/-- **Kiselev with `w = 0` is Ricci-flat** — the `c/r` term is a pure mass shift.

This is the dust degeneration: `f = 1 − 2M/r − c/r = 1 − 2(M + c/2)/r`, Schwarzschild with
mass `M + c/2`.  Both brackets vanish identically, by `kiselevLapse_areal` and
`kiselevLapse_radial` at `w = 0`. -/
theorem kiselev_ricciFlat_of_w_eq_zero {M c : ℝ} {x : Fin 4 → ℝ} (hr : 0 < x 1)
    (hs : Real.sin (x 2) ≠ 0)
    (hF : ∀ᶠ s in 𝓝 (x 1), kiselevF M c 0 s ≠ 0) :
    RicciFlatAt (kiselev M c 0) x := by
  have hA : 1 - kiselevF M c 0 (x 1) - x 1 * kiselevF₁ M c 0 (x 1) = 0 := by
    rw [kiselevLapse_areal M c 0 hr]; ring1
  have hB : kiselevF₂ M c 0 (x 1) / 2 + kiselevF₁ M c 0 (x 1) / x 1 = 0 := by
    rw [kiselevLapse_radial M c 0 hr]; ring1
  intro b d
  rw [ricci_kiselev hr hs hF b d]
  fin_cases b <;> fin_cases d <;>
    simp only [ssRicci, Fin.isValue] <;>
    simp [hA, hB]

end GRLab
