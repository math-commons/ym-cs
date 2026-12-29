import LoopTimePanelBound
/-!
# Limiting packet form, positivity, and exact time-zero identities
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

namespace Panel

structure Kernel (l : ℕ) (u : Ultrafilter Index) (C : Family) where
  val : Labelled → Labelled → ℂ
  limit : ∀ x y, Tendsto (fun i => observed C l i x y) u (𝓝 (val x y))
  positive : ∀ {ι : Type} [Fintype ι] (v : ι → Labelled),
    LinkRP.formPositive (fun x y => val (v y) (v x))
  contract : ∀ {ι : Type} [Fintype ι] (v : ι → Labelled) (j : ℕ),
    LinkRP.formPositive (fun x y => val (v y) (v x) - val (label j (v y)) (label j (v x)))

theorem kernel (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S) :
    Nonempty (Kernel l u C) := by
  choose K p using obs_limit e a
  refine ⟨K,p,fun v => ?_,fun v j => ?_⟩
  · exact Grid.closed_form (positive e a v) fun _ _ => p _ _
  exact Grid.closed_form (contract e a v j) fun _ _ => (p _ _).sub (p _ _)

namespace Kernel
variable (R : Kernel l u C)

lemma hermitian (x y : Labelled) : R.val x y = conj (R.val y x) :=
  LinkRP.adjoint_entry (R.positive ![x,y]) 0 1

lemma balance (x y : Labelled) (j : ℕ) :
    R.val (label j x) y = R.val x (label j y) :=
  tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (R.limit _ _)
    (Eventually.of_forall fun i => label_shift C l i x y j)

lemma respects {x y : Labelled} (h : ∀ i, between C l i x = between C l i y) (z : Labelled) :
    R.val x z = R.val y z :=
  tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (R.limit _ _)
    (Eventually.of_forall fun i => congrArg (fun f => site l i f (between C l i z)) (h i))

lemma line_insert (x : History) (j : ℕ) (y : Labelled) :
    R.val (label j (line x)) y = R.val (line (History.mark j x)) y :=
  R.respects (fun i => between_line _ _ i _ _) y

lemma commute (x y : Labelled) (j k : ℕ) :
    R.val (label j (label k x)) y = R.val (label k (label j x)) y :=
  R.respects (fun i => between_swap _ _ i _ _ _) y

lemma clovers (a : Clovers l u) (x y : Local) :
    R.val (clover x) (clover y) = InfiniteBox.kernel l y.source x.source :=
  tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (Local.converge a (x.offset (-1)) y)
    (Eventually.of_forall fun i => site_clover l i x y)

lemma loops (a : (experiment C).HasLimit u l S) (x y : History) :
    R.val (line x) (line y) = overlap S x y :=
  tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (a.kernel _ _)
    (Eventually.of_forall fun i => site_read C l i x y)

end Kernel

end Panel
end Mixed

#print axioms Mixed.Panel.kernel
#print axioms Mixed.Panel.Kernel.hermitian
#print axioms Mixed.Panel.Kernel.balance
#print axioms Mixed.Panel.Kernel.respects
#print axioms Mixed.Panel.Kernel.line_insert
#print axioms Mixed.Panel.Kernel.commute
#print axioms Mixed.Panel.Kernel.clovers
#print axioms Mixed.Panel.Kernel.loops

end YMCS.Torus.WilsonLoop.Time
