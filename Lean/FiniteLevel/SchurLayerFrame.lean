import SchurLayerChain
import SchurTrace
/-!
# Gaussian disintegration for an arbitrary choice of the actual signed-layer form
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : YMCS.Torus.Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c b ε δ η γ D : ℝ} {J : Comparison.Laws (fine l M)} {U : Comparison.Window l M}
    {hs : 0 ≤ Comparison.heat τ ε} (h : LayerCut t c b ε δ η γ D B E J U hs)

open ProbabilityTheory MeasureTheory

local instance highMeasure : MeasurableSpace (Space2 l M) := borel _
local instance highBorel : BorelSpace (Space2 l M) := ⟨rfl⟩

def sliceKernel (W : CoreForm E t 0) (ε : ℝ) (F : Fields (fine l M) → ℂ) (x : Fields M) :=
  ∫ z, F (lowLift E x + offsetAt W ε z) ∂stdGaussian (Space2 l M)

include h in
theorem slice_to_route (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ)) (W : CoreForm E t 0) :
    ∃ v : Form (Slice.bare l M τ (normalizedAction β A) 1 1),
      v.op = W.op ∧ sliceKernel W ε = Route.kernel B v := by
  obtain ⟨v,e,f⟩ := link_at h he sq W
  refine ⟨v,e,?_⟩
  funext F x
  simp only [sliceKernel,Route.kernel,f]

namespace Frame

include h in
theorem accepted_average (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (hl : 3 ≤ l.val)
    (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ)) (W : CoreForm E t 0)
    (s : Frame τ M (β/l.val) (Schur.step l M τ C)) :
    ∃ r : Frame τ (fine l M) β C,
      ∀ F, r.Good F → r.avg F = s.avg (sliceKernel W ε F) := by
  obtain ⟨v,_,e⟩ := slice_to_route h he sq W
  refine ⟨extend B old ht v hl s,fun F f => ?_⟩
  rw [e]
  exact disintegrate B old ht v hl s f.1 f.2

end Frame

#print axioms slice_to_route
#print axioms Frame.accepted_average

end YMCS.Curvature.Block
