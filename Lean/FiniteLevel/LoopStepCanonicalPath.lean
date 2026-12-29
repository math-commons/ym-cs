import LoopStepCanonicalOne
/-!
# Same-torus uniqueness of a full restricted history on the contracted chart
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

variable {A₁ A₂ : Field M → ℝ} {X Y : Laws M} {k : ℤ} {n : ℕ} {β' : ℝ}

/-- One-torus uniqueness on the whole contracted chart. There is no cost
depending on the period, volume, or depth. Outside the chart the cuts
need not agree. -/
theorem path (ht : 0 < τ) (pc : 0 < c)
    (x : CutPath l τ t c b δ η γ D k n β A₁ X)
    (y : CutPath l τ t c b δ η γ D k n β' A₂ Y) (eq : β = β') :
    A₁ =ᶠ[𝓝 1] A₂ ∧ Same t c X Y := by
  induction x generalizing β' with
  | start M β =>
    cases y with
    | start _ β' =>
      subst β'
      exact ⟨EventuallyEq.rfl,fun _ _ _ => rfl⟩
  | @next n M β ε A P B E J W h p _ s hs d ih =>
    cases y with
    | @next _ _ β' ε' A' P' B' E' J' W' h' p' _ s' hs' d' =>
      have g : 0 < (l.val:ℝ) := by positivity
      have v : β = β' := (div_left_inj' g.ne').mp eq
      subst β'
      have q : 0 < β := pos_of_mul_pos_left (s.trans_gt g) (sq_nonneg _)
      have a : ε = ε' := by
        have z := mul_left_cancel₀ q.ne' (s.trans s'.symm)
        nlinarith only [z,p,p']
      subst ε'
      obtain ⟨u,r⟩ := ih h' rfl
      exact step d d' h.laws.1 h'.laws.1 ht pc u r

theorem same {p : Axial.Setup l τ k} (ht : 0 < τ)
    (x : ReadAt p γ D M β n X) (y : ReadAt p γ D M β n Y) :
    Same p.t p.c X Y := by
  obtain ⟨_,a⟩ := x
  obtain ⟨_,z⟩ := y
  exact (path ht p.room.live a z rfl).2

end Canonical

end Step

#print axioms Step.Canonical.path
#print axioms Step.Canonical.same

end YMCS.Torus.WilsonLoop.Time
