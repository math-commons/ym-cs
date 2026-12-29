import LoopTimeRankDependence
/-!
# Finite stationary dimension of the full mixed history space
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

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

variable (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)
variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω) (W : Fin m → Chain u)

open CommonTime Five.Exterior.LimitRank
variable (s : Scalar l r)
variable {F₀ : Period → ℝ} {z₀ : ℝ}
variable (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z₀ d (pref d) μ)
    (p : 0 < d) (v : 0 < μ)

open InfiniteBox (fixedSpace fixed_closed fixed_iff)

omit [CompleteSpace E] in
/-- The dense-image argument of SlabRankDimension with an arbitrary indexing type. -/
lemma finite_image {I : Type} {ψ : I → E} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : E →L[ℂ] B) (h : Function.Surjective P)
    (dense : Dense (Submodule.span ℂ (Set.range ψ) : Set E))
    (w : ∀ (k : ℕ), r < k → ∀ W : Fin k → I,
      ¬ LinearIndependent ℂ (fun i => P (ψ (W i)))) :
    FiniteDimensional ℂ B ∧ Module.finrank ℂ B ≤ r := by
  obtain ⟨S,a,b,i⟩ := exists_linearIndependent ℂ (Set.range (P ∘ ψ))
  have bound (k) (e : Fin k ↪ S) : k ≤ r := by
    have y (j) : ∃ z, P (ψ z) = (e j : B) := a (e j).property
    choose W g using y
    by_contra! p
    apply w k p W
    simp_rw [g]
    exact i.comp e e.injective
  haveI : Finite S := by
    by_contra t
    haveI := not_finite_iff_infinite.mp t
    let e : Fin (r+1) ↪ S := ⟨fun j => Infinite.natEmbedding S j,
      fun _ _ p => Fin.ext ((Infinite.natEmbedding S).injective p)⟩
    exact (Nat.not_succ_le_self r) (bound _ e)
  letI := Fintype.ofFinite S
  have k := bound _ (Fintype.equivFin S).symm.toEmbedding
  let T := Submodule.span ℂ S
  haveI : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.toFinite S)
  have x : T = ⊤ := by
    have p : (Submodule.span ℂ (Set.range ψ) : Set E) ⊆ P ⁻¹' (T : Set B) := by
      intro z hz
      change P z ∈ Submodule.span ℂ S
      erw [b,Set.range_comp,← Submodule.map_span P.toLinearMap]
      exact ⟨z,hz,rfl⟩
    apply Submodule.eq_top_iff'.mpr
    intro z
    obtain ⟨v,rfl⟩ := h z
    exact closure_minimal p (T.closed_of_finiteDimensional.preimage P.continuous) (dense v)
  have g : Function.Surjective T.subtype :=
    fun z => ⟨⟨z,by rw [x];trivial⟩,rfl⟩
  refine ⟨FiniteDimensional.of_surjective T.subtype g,?_⟩
  have j : Module.finrank ℂ T = Fintype.card S := by
    have a := finrank_span_eq_card i
    rw [Subtype.range_coe] at a
    exact a
  rw [x,finrank_top] at j
  exact j.le.trans k



include e b law A s f a p v in
theorem invariant_bound :
    FiniteDimensional ℂ (fixedSpace (A.flow e law)) ∧
      Module.finrank ℂ (fixedSpace (A.flow e law)) ≤ d^2 := by
  let D := A.flow e law
  haveI : IsClosed (fixedSpace D : Set E) := fixed_closed D
  haveI : CompleteSpace (fixedSpace D) := IsClosed.completeSpace_coe
  let P := (fixedSpace D).orthogonalProjectionOnto
  have j : Function.Surjective P := fun z =>
    ⟨z,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z⟩
  refine finite_image P j A.total ?_
  intro k h Y g
  obtain ⟨c,y,w⟩ := dependent e b law A Y s f a p v h
  have z : P (∑ i, c i • ω (Y i)) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    ((Submodule.mem_orthogonal _ _).mpr (fun x hx => w x ((fixed_iff _).mp hx)))
  simp only [map_sum,map_smul] at z
  have j : c = 0 := funext (Fintype.linearIndependent_iff.mp g c z)
  simp [j] at y

end Rank
end Mixed

#print axioms Mixed.Rank.finite_image
#print axioms Mixed.Rank.invariant_bound

end YMCS.Torus.WilsonLoop.Time
