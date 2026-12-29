import LevelSlopeDressed
import LevelSlopeCheck
/-!
# Quantitative estimate along a compatible link
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Slope
open Repeat
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {i : ℕ} {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate i P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
open Weighted
variable {I : Laws (fine l M)} {a b d ρ θ D₀ : ℝ} {ht : 0 < t} {γ : Grid D₀ θ k l.val}
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open Real
theorem link_step (g : Scheme P t h) (ph : 0 < h) (hy : h ≤ P.y) (hy₀ : 0 < ρ) (hp : h ≤ ρ)
    (room : Repeat.Room P a g.d g.s.η) (hd : 0 < δ) (he : 0 < ε) (cut : 5*δ ≤ highRadius g.s)
    (bill : ∀ x, Vertex.price g.s x δ 2 * supportPrice g.s (Dressed.bulk g.s P.L) ≤ ε/4*(δ/x)^2)
    (hk : 1 ≤ k) (hb : 0 < β)
    (tiny : Dressed.constantAt g.s J δ*k/β ≤ ε/4)
    (old : P.Has i (fine l M) β C A G) (link : KernelAt P i G F B E)
    (real : Tent.LocalCorrection ht J ρ h β k I (candidate i P.t β A G))
    (phase : SignedInput.Rows I ht J ρ h k) :
    Slope.Check ε (Dressed.constantAt g.s J δ) k E I a δ (√(β/l.val))⁻¹ := by
  intro u hu Z
  have d₀ := Dressed.density real phase hy₀ hp
  obtain ⟨v₀,v₁,v₂⟩ := room old link u hu
  have z := g.roots link.kinetic _ v₀ Z
  have scale : 0 < β/l.val := by positivity
  exact later_linear ph hy hp g.transform g.pure g.row (P.core.disk old).disk
    d₀ z v₂ g.chart v₁ hd he cut (bill _) hk hb (inv_pos.mpr (sqrt_pos.mpr scale))
    (Seed.units scale) tiny

#print axioms link_step

end Slope

end YMCS.Level.PureGuard
