import LevelSlopeBare
import LevelSlopeCheck
/-!
# The initial physical transfer with a measured slope
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Slope
open Seed
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate 0 P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
variable {s : Scale l P.m P.H} {b : ℝ}
theorem initial (u : P.Has 0 (fine l M) β C A G) (a : KernelAt P 0 G F B E)
    (ht : 0 < t) (hd : 0 < δ) (he : 0 < ε)
    (cut : 5*δ ≤ highRadius s)
    (chart : ChartSize s.ρ b)
    (room : ∀ x : Space M, ‖x‖ ≤ h/2 → Small P.q (lift x) ∧
      Small b (lift x) ∧ Small s.η (E.center (lift x)))
    (bulk : Vertex.price s t δ 2 * supportPrice s (classPrice s 1) ≤ ε/4*(δ/t)^2)
    (hn : 1 ≤ k) (hb : 0 < β) (scale : OutputUnits β l t)
    (tiny : Vertex.coeff s δ * k / β ≤ ε/4) :
    Slope.Check ε (Vertex.coeff s δ) k E (Laws.start _ β k) h δ t := by
  unfold Slope.Check
  intro x hx
  obtain ⟨d,g,y⟩ := room x hx
  have c := (a.kinetic.matched.2.2.1 _ d).2
  unfold Slice.Controlled at c
  rw [normalized u] at c ⊢
  obtain ⟨W,w⟩ := c
  intro Z
  exact bare_linear ht hd he cut (controls w Z) y chart g bulk hn hb scale tiny

#print axioms initial

end Slope

end YMCS.Level.PureGuard
