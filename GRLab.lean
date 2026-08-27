/-
# GRLab — coordinate-level pseudo-Riemannian curvature

Mathlib (v4.32.0) contains no curvature of any kind: `christoffel`, `ricci`,
`riemannCurvature`, `scalarCurvature`, `sectionalCurvature`, `Lorentzian` and
`PseudoRiemannian` all have zero hits in the whole library, and the one metric structure
that does exist (`RiemannianMetric`, `Mathlib/Topology/VectorBundle/Riemannian.lean`)
hard-codes positive definiteness in its `pos` field, so it cannot carry signature
`(-,+,+,+)`.

`GRLab` builds the chart-level tensor calculus a general relativist actually computes
with: a metric is a matrix-valued function on an open set of `ℝⁿ`, and
Christoffel/Riemann/Ricci/Einstein are the literal index formulas.

On top of the framework sit machine-checked **exact solutions**:

* Schwarzschild — `R_μν = 0` (and Birkhoff uniqueness in this gauge);
* Schwarzschild–de Sitter and static de Sitter — `R_μν = Λ g_μν`;
* Reissner–Nordström — `G_μν = 8π T_μν` for the *defined* Maxwell stress-energy tensor
  of the Coulomb field, i.e. the Einstein equation with the defined Maxwell stress tensor (Maxwell's equations are not stated);
* ingoing Vaidya — `R_μν = (2 m′(v)/r²) δ^v_μ δ^v_ν`, rank-at-most-one null dust (rank one wherever m′(v) ≠ 0), for an
  arbitrary once-differentiable mass function (not static, not diagonal);
* spatially flat FLRW — the Friedmann equations in Einstein-tensor form;
* Kiselev — a quintessence lapse with a real-power radial profile;
* Minkowski in spherical coordinates — flat, as a check that the cancellations are real.

`README.md` records the architecture, the conventions and their textbook sources, the
independent symbolic cross-checks that fixed every lemma statement before any Lean proof was
attempted, and the scope limits.
-/
import GRLab.Pderiv
import GRLab.Curvature
import GRLab.Flat
import GRLab.StaticSpherical
import GRLab.SSRicci
import GRLab.Lapse
import GRLab.Schwarzschild
import GRLab.Birkhoff
import GRLab.SSEinstein
import GRLab.ReissnerNordstrom
import GRLab.DeSitter
import GRLab.Kiselev
import GRLab.VaidyaChart
import GRLab.VaidyaGamma
import GRLab.Vaidya
import GRLab.FLRW
import GRLab.Portable
