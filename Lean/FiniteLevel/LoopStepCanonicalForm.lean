import LoopStepCanonicalCenter
/-!
# Uniqueness of the high quadratic operator on the full angle window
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

theorem equal_ops {U : Field (fine l M)} {V : Field M}
    {O O' : Space2 l M →ₗ[ℝ] Space2 l M}
    (p : ReadsOp P V U τ O) (p' : ReadsOp P' V U τ O')
    (h : P =ᶠ[𝓝 U] P') : O = O' := by
  obtain ⟨F,rfl⟩ := p
  obtain ⟨G,rfl⟩ := p'
  apply LinearMap.ext
  apply HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
    G.symm F.symm G.second F.second
  filter_upwards [(at_displaced U).eventually h] with x y
  change Slice.bare l M τ P V U x = _
  rw [Slice.bare,Slice.bare,y]

theorem ops_germ (a : SmoothBranch E t c) (a' : SmoothBranch E' t c)
    (v : Continuation.Returns E W t c ε δ) (v' : Continuation.Returns E' W' t c ε δ)
    (p : 0 < c) (d : P =ᶠ[𝓝 1] P') (h : E.center =ᶠ[𝓝 1] E'.center) :
    localOp E t =ᶠ[𝓝 0] localOp E' t := by
  have g := exp_tends M t
  have m : ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ‖u‖ ≤ c :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using p))
  have q : normalizedAction β P =ᶠ[𝓝 1] normalizedAction β P' := by
    filter_upwards [d] with V e
    rw [normalizedAction,normalizedAction,e]
  filter_upwards [m,g.eventually h,((center_tends E).comp g).eventually q.eventually_nhds]
    with w b e k
  have r := actual_op a' v' b
  rw [← e] at r
  exact equal_ops (actual_op a v b) r k

theorem ops (a : SmoothBranch E t c) (a' : SmoothBranch E' t c)
    (h : localOp E t =ᶠ[𝓝 0] localOp E' t) (b : ‖u‖ ≤ c) :
    localOp E t u = localOp E' t u := by
  obtain ⟨s,p,d,g⟩ := a
  obtain ⟨s',p',d',g'⟩ := a'
  ext x i j
  refine continue_real (u := fun w => localOp E t w x i j)
    (v := fun w => localOp E' t w x i j)
    (lt_min p p') (fun w k => smooth_value (g w (lt_min_iff.mp k).1).2.1 _ _ _)
      (fun w k => smooth_value (g' w (lt_min_iff.mp k).2).2.1 _ _ _) ?_ (b.trans_lt (lt_min d d'))
  filter_upwards [h] with w z
  rw [z]

end Canonical

end Step

#print axioms Step.Canonical.equal_ops
#print axioms Step.Canonical.ops_germ
#print axioms Step.Canonical.ops

end YMCS.Torus.WilsonLoop.Time
