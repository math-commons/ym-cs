import LoopTimeMixedTests
/-!
# A common reflection-positive kernel with mixed entries and translated states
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

structure Combined (l : ℕ) (u : Ultrafilter Index) (C : Family) (S : Grid.Data) where
  val : Test → Test → ℂ
  limit : ∀ x y, Tendsto (fun i => matrix C l i x y) u (𝓝 (val x y))
  positive : ∀ {ι : Type} [Fintype ι] (v : ι → Test),
    LinkRP.formPositive (fun i j => val (v j) (v i))
  locals : ∀ x y, val (.inl x) (.inl y) = InfiniteBox.kernel l y.source x.source
  loops : ∀ x y, val (.inr x) (.inr y) = overlap S x.story y.story
  balance : ∀ t x y, val (push t x) y = val x (push t y)

theorem combined (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S) :
    Nonempty (Combined l u C S) := by
  choose K b using matrix_limit e a
  refine ⟨K,b,?_,?_,?_,?_⟩
  · intro ι _ v
    refine InfiniteBox.positive_limit (F:=(u : Filter Index))
      (A:=fun i j k => matrix C l i (v k) (v j)) ?_ (fun j k => b _ _)
    filter_upwards [eventually_all.mpr fun j => eval_early e a (v j)] with i g
    exact XJ.form (split i) (InfiniteBox.held i.2) l (eval C l i ∘ v) g
  · exact fun x y => tendsto_nhds_unique (b _ _) (Local.converge a.clovers x y)
  · exact fun x y => tendsto_nhds_unique (b _ _) (Wire.converge x y e a)
  exact fun t x y => tendsto_nhds_unique_of_eventuallyEq (b _ _) (b _ _)
    (Eventually.of_forall fun i => matrix_shift C l i x y t)

lemma Combined.hermitian (K : Combined l u C S) (x y : Test) :
    K.val x y = conj (K.val y x) :=
  LinkRP.adjoint_entry (K.positive ![x,y]) 0 1

end Mixed

#print axioms Mixed.combined
#print axioms Mixed.Combined.hermitian

end YMCS.Torus.WilsonLoop.Time
