import LoopTimeAdjoint
/-!
# An explicit countable Wilson operator core for the physical Hamiltonian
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

namespace Transfer

variable (A : CommonTime.Flow E) [CompleteSpace E] {I : Type}

def width (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0)+1)

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

lemma width_down : Tendsto width atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall width_pos⟩

def meanPair (r : ℝ≥0) : E →L[ℂ] (support A × support A) :=
  (meanMap A r).prod ((diff (reduced A) r).comp (project A))

lemma meanPair_apply (r : ℝ≥0) (x : E) :
    meanPair A r x = (average A r x,diff (reduced A) r (project A x)) := rfl

lemma pair_limit {x y : support A} (p : energyGraph (reduced A) x y) :
    Tendsto (fun r => meanPair A r (x:E)) (𝓝[>] 0) (𝓝 (x,y)) := by
  simp only [meanPair_apply,project_self]
  exact (mean_converges A x).prodMk_nhds ((limit_iff (reduced A) x y).mp p)

/-- Graph vectors obtained by averaging the original family in arbitrarily thin time slabs. -/
def averageCore (u : I → E) (i : I × ℕ) : support A × support A :=
  meanPair A (width i.2) (u i.1)

lemma meanCore_contains {u : I → E} (h : Dense (Submodule.span ℂ (Set.range u) : Set E))
    (x : E) (n : ℕ) :
    meanPair A (width n) x ∈ (Submodule.span ℂ (Set.range (averageCore A u))).topologicalClosure := by
  let L := meanPair A (width n)
  let C := Submodule.span ℂ (Set.range (averageCore A u))
  have m : Submodule.span ℂ (Set.range u) ≤ C.comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (s := Set.range (averageCore A u))
      (show L (u i) ∈ _ from ⟨(i,n),rfl⟩)
  have e : Set.MapsTo L (Submodule.span ℂ (Set.range u)) C := fun _ p => m p
  exact e.closure L.continuous (h x)

theorem operator_core {u : I → E} (h : Dense (Submodule.span ℂ (Set.range u) : Set E)) :
    (Submodule.span ℂ (Set.range (averageCore A u))).topologicalClosure =
    (hamiltonian (reduced A)).graph := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (hamiltonian_closed A)) ?_
  · rintro _ ⟨i,rfl⟩
    exact mean_graph A _ _
  · rintro ⟨x,y⟩ p
    have q := (domain_iff (reduced A) x y).mp p
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      ((pair_limit A q).comp width_down) ?_
    exact Eventually.of_forall fun n => meanCore_contains A h x n

end Transfer

open Transfer

theorem Model.wilson_core [CompleteSpace E] (A : Model S E) :
    (Submodule.span ℂ (Set.range (averageCore A.flow A.probe))).topologicalClosure =
      (hamiltonian (reduced A.flow)).graph :=
  operator_core A.flow A.total_probes

#print axioms Transfer.width_pos
#print axioms Transfer.width_down
#print axioms Transfer.meanPair_apply
#print axioms Transfer.pair_limit
#print axioms Transfer.meanCore_contains
#print axioms Transfer.operator_core
#print axioms Model.wilson_core

end YMCS.Torus.WilsonLoop.Time
