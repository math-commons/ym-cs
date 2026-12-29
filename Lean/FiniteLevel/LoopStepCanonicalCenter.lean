import LoopStepStopVariation
/-!
# Uniqueness of the stationary lift on one torus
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

theorem germ {C C' : Schur.Cov (fine l M)} (B : Branch l M β τ A)
    (B' : Branch l M β τ A') (s : Solved τ (fine l M) β C A)
    (s' : Solved τ (fine l M) β C' A') (ht : 0 < τ) (q : A =ᶠ[𝓝 1] A') :
    B.center =ᶠ[𝓝 1] B'.center ∧ B.output =ᶠ[𝓝 1] B'.output := by
  suffices y : ∀ᶠ V in 𝓝 (1:Field M), B.center V = B'.center V ∧ B.output V = B'.output V from
    ⟨y.mono fun _ h => h.1, y.mono fun _ h => h.2⟩
  filter_upwards [minimum B s ht tendsto_id (center_tends B'),
    minimum B' s' ht tendsto_id (center_tends B),center_tree B,center_tree B',
    (center_tends B).eventually q,(center_tends B').eventually q] with V m m' b b' z z'
  have h := m b'
  have h' := m' b
  have d : Vacuum.charge l M β τ A V (B'.center V) = B'.output V := by
    change _ = Vacuum.charge l M β τ A' V (B'.center V)
    rw [Vacuum.charge,Vacuum.charge,z']
  have d' : Vacuum.charge l M β τ A' V (B.center V) = B.output V := by
    change _ = Vacuum.charge l M β τ A V (B.center V)
    rw [Vacuum.charge,Vacuum.charge,z]
  rw [id_eq,d] at h
  rw [id_eq,d'] at h'
  exact ⟨h'.2 h.1, le_antisymm h.1 h'.1⟩

theorem centers (a : SmoothBranch E t c) (a' : SmoothBranch E' t c)
    (h : E.center =ᶠ[𝓝 1] E'.center) (b : ‖u‖ ≤ c) :
    E.center (expPoint t u) = E'.center (expPoint t u) := by
  obtain ⟨s,p,d,g⟩ := a
  obtain ⟨s',p',d',g'⟩ := a'
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  refine continue_real (u := fun w => (E.center (expPoint t w) e).val i j)
    (v := fun w => (E'.center (expPoint t w) e).val i j)
    (lt_min p p') (fun w k => (g w (lt_min_iff.mp k).1).1 _ _ _)
      (fun w k => (g' w (lt_min_iff.mp k).2).1 _ _ _) ?_ (b.trans_lt (lt_min d d'))
  filter_upwards [(exp_tends M t).eventually h] with w j
  rw [j]

end Canonical

end Step

#print axioms Step.Canonical.germ
#print axioms Step.Canonical.centers

end YMCS.Torus.WilsonLoop.Time
