import LoopTimeRectRoom
/-!
# A criterion using three pure clover norms on a general time period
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle

open Corridor (Cutoff doubled_test)
variable {v : Local} {s : ℝ≥0} {M : ℝ} {i : Box} {m : ℤ}

def evaluate (v : Local) (l : ℕ) (i : Box) := look l i v.source.data (v.sites i.mesh)

lemma double_entry (r : 0 < s) (c : Cutoff v s) (l : ℕ) (i : Box) :
    tr (ticks s i.mesh) (twin (evaluate v l i)) =
      InfiniteBox.sign v.source.data • evaluate (doubled_test r c) l i := by
  change tr _ (twin (look l i v.source.data (v.sites i.mesh))) = _
  rw [look_twin,tr_smul,look_tr]
  rfl

lemma guard (h : Hot i) (a : 0 < quarter i)
    (p : Room (v.sites i.mesh) m) (r : m ≤ quarter i)
    (u : 1 ≤ M) (b : sq l (evaluate v l i) ≤ M)
    (x : sq l (tr m (twin (evaluate v l i))) ≤ M)
    (y : sq l (tr m (twin (evaluate (v.offset (-1)) l i))) ≤ M) :
    Frame l (evaluate v l i) (quarter i) m M := by
  have n : quarter i + quarter i ≤ length i := by unfold quarter; omega
  have t : Small l (evaluate v l i) m M :=
    ⟨fun _ j k => twin_safe l v.source.data (Z:=v.sites i.mesh)
      (fun h => by have := p h; omega) j k,x⟩
  refine ⟨h,a,n,r,fun d q e => p.forwards r q e l v.source.data,
    p.backwards r l v.source.data,u,b,t,?_⟩
  have w : quarter i + quarter i - length i = 0 ∨ quarter i + quarter i - length i = -1 := by
    unfold quarter; omega
  rcases w with w|w
  · rw [w,tr_zero]
    exact t
  rw [w]
  change Small l (tr (-1) (look l i v.source.data (v.sites i.mesh))) m M
  rw [look_tr]
  exact ⟨fun _ j k => twin_safe _ _ (p.offset_minus (-1) (by norm_num)) j k,y⟩

lemma site_smul (l : ℕ) (z : ℂ) (f : Obs i) :
    site l i (z • f) (z • f) = (conj z * z) * site l i f f := by
  unfold site
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation _ _) (funext fun U => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.double_entry
#print axioms Mixed.Rectangle.guard
#print axioms Mixed.Rectangle.site_smul

end YMCS.Torus.WilsonLoop.Time
