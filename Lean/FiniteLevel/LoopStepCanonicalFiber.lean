import LoopStepCanonicalForm
/-!
# Equality of the two real cuts and reentry of all their restored fields
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving

variable {l : ℕ+} {M : Shape} {β τ t c ε δ b η γ D : ℝ}
    {A A' P P' : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {B' : Branch l M β τ A'}
    {E : Branch l M β τ P} {E' : Branch l M β τ P'}
    {J J' : Laws (fine l M)} {W W' : Comparison.Window l M}
    {u : AngleSlot M → ℝ} {hs : 0 ≤ heat τ ε}

theorem whiten_eq {f g : Space2 l M → ℝ} (F : Slice.Form f) (G : Slice.Form g)
    (k : F.op = G.op) (ε : ℝ) : whiten F ε = whiten G ε := by
  cases F
  cases G
  simp only at k
  cases k
  rfl

theorem fibers (a : SmoothBranch E t c) (a' : SmoothBranch E' t c)
    (v : Continuation.Returns E W t c ε δ) (v' : Continuation.Returns E' W' t c ε δ)
    (p : 0 < c) (d : P =ᶠ[𝓝 1] P') (h : E.center =ᶠ[𝓝 1] E'.center) (b : ‖u‖ ≤ c) :
    W.fiber (expPoint t u) = W'.fiber (expPoint t u) := by
  have k := ops a a' (ops_germ a a' v v' p d h) b
  have e := centers a a' h b
  obtain ⟨_,_,x,f⟩ := a
  obtain ⟨_,_,x',f'⟩ := a'
  obtain ⟨F⟩ := v.forms _ b
  obtain ⟨G⟩ := v'.forms _ b
  have o : F.op = G.op := ((f u (b.trans_lt x)).2.2 F).trans
    (k.trans ((f' u (b.trans_lt x')).2.2 G).symm)
  rw [(v.cut _ b F).1.same,(v'.cut _ b G).1.same,whiten_eq F G o,e]

theorem restore_in (v : Continuation.Returns E W t c ε δ)
    (b : ‖u‖ ≤ c) (z) (hz : z ∈ W.fiber (expPoint t u)) :
    Reenters t c (restore l M z) := by
  obtain ⟨F⟩ := v.forms _ b
  obtain ⟨q,r⟩ := v.cut _ b F
  rw [q.same] at hz
  obtain ⟨_,⟨X,hX,rfl⟩,rfl⟩ := hz
  rw [q.restore_eq]
  exact r X hX

end Canonical

end Step

#print axioms Step.Canonical.whiten_eq
#print axioms Step.Canonical.fibers
#print axioms Step.Canonical.restore_in

end YMCS.Torus.WilsonLoop.Time
