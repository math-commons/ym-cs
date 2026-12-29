import LoopTimeMixedFlow
/-!
# Transport of gap and activity tests along intertwining isometries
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

variable [CompleteSpace E]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

open CommonTime
variable {D : Flow E} {B : Flow G}

omit [CompleteSpace E] [CompleteSpace G] in
lemma sharp_iso (I : G →ₗᵢ[ℂ] E) (k : ∀ t x, D.T t (I x) = I (B.T t x)) (x : G) :
    sharp D μ (delta D (I x)) ↔ sharp B μ (delta B x) := by
  have d : delta D (I x) = I (delta B x) := by rw [delta,k,delta,map_sub]
  simp only [d,sharp,k,I.norm_map]

omit [CompleteSpace E] [CompleteSpace G] in
lemma delta_iso (I : G →ₗᵢ[ℂ] E) (k : ∀ t x, D.T t (I x) = I (B.T t x)) (x : G) :
    delta D (I x) = 0 ↔ delta B x = 0 := by
  simp only [delta,k,← map_sub,map_eq_zero_iff I I.injective]

omit [CompleteSpace E] in
theorem activity (D : Flow E) {ι : Type} {v : ι → E}
    (d : Dense (Submodule.span ℂ (Set.range v) : Set E)) :
    Active D ↔ ∃ i, delta D (v i) ≠ 0 := by
  constructor
  · intro h
    by_contra! e
    exact trivial_of_constant D (generates_of_total D d) e h
  rintro ⟨i,g⟩
  exact ⟨_,delta_excited D _,g⟩

omit [CompleteSpace E] in
lemma restrict_gap (I : G →ₗᵢ[ℂ] E) (k : ∀ t x, D.T t (I x) = I (B.T t x)) (b : Gap D μ) :
    Gap B μ := by
  have d : Dense (Submodule.span ℂ (Set.range (id : G → G)) : Set G) :=
    fun x => subset_closure (Submodule.subset_span (Set.mem_range_self x))
  exact CommonTime.transfer B (generates_of_total B d) fun i =>
    (sharp_iso I k i).mp (b _ (delta_excited D _))

end Mixed

#print axioms Mixed.sharp_iso
#print axioms Mixed.delta_iso
#print axioms Mixed.activity
#print axioms Mixed.restrict_gap

end YMCS.Torus.WilsonLoop.Time
