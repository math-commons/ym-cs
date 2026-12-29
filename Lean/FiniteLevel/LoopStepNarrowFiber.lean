import LoopStepNarrowForm
/-!
# Exact physical identification of a reduced high cap and nesting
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

variable {t' c' δ' : ℝ}

namespace Nested
variable (d : Nested t c t' c')
include d

/-- The smaller physical fiber is obtained by changing only the clipping
radius in the coordinates of the second, larger real chart. -/
theorem exact (a : SmoothBranch E t c) (a' : SmoothBranch E' t' c')
    (v : Continuation.Returns E W t c ε δ) (v' : Continuation.Returns E' W' t' c' ε δ')
    (q : P =ᶠ[𝓝 1] P') (h : E.center =ᶠ[𝓝 1] E'.center) (b : ‖u‖ ≤ c)
    (G : CoreForm E' t' (scaleTo t t' u)) :
    W.fiber (expPoint t u) =
      expAt (fun i : Free l M => E'.center (expPoint t u) i.val) ''
        (whiten G ε '' balls l M (δ/ε)) := by
  have k := d.ops a a' (d.ops_germ a a' v v' q h) b
  have e := d.centers a a' h b
  obtain ⟨_,_,x,f⟩ := a
  obtain ⟨_,_,x',f'⟩ := a'
  obtain ⟨F⟩ := v.forms _ b
  have o : F.op = G.op := ((f u (b.trans_lt x)).2.2 F).trans
    (k.trans ((f' _ ((d.inside b).trans_lt x')).2.2 G).symm)
  rw [(v.cut _ b F).1.same,whiten_eq F G o,e]

theorem sub (a : SmoothBranch E t c) (a' : SmoothBranch E' t' c')
    (v : Continuation.Returns E W t c ε δ) (v' : Continuation.Returns E' W' t' c' ε δ')
    (q : P =ᶠ[𝓝 1] P') (h : E.center =ᶠ[𝓝 1] E'.center)
    (b : ‖u‖ ≤ c) (z : δ ≤ δ') (p : 0 < ε) :
    W.fiber (expPoint t u) ⊆ W'.fiber (expPoint t u) := by
  obtain ⟨G⟩ := v'.forms _ (d.inside b)
  have m := (v'.cut _ (d.inside b) G).1.same
  rw [d.exact a a' v v' q h b G]
  conv_rhs => rw [← d.exp,m]
  conv_lhs => lhs; rw [← d.exp]
  apply Set.image_mono
  apply Set.image_mono
  intro X e i
  exact (e i).trans (div_le_div_of_nonneg_right z p.le)

end Nested
end Canonical

end Step

#print axioms Step.Canonical.Nested.exact
#print axioms Step.Canonical.Nested.sub

end YMCS.Torus.WilsonLoop.Time
