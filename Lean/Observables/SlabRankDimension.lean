import SlabRankSpace

/-!
# Dimension of the invariant sector on the whole generated space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

lemma finite_image {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : E →L[ℂ] B) (h : Function.Surjective P)
    (u : Dense (Submodule.span ℂ (Set.range φ) : Set E))
    (w : ∀ (k : ℕ), r < k → ∀ W : Fin k → StateWord,
      ¬ LinearIndependent ℂ (fun i => P (φ (W i)))) :
    FiniteDimensional ℂ B ∧ Module.finrank ℂ B ≤ r := by
  obtain ⟨S,a,b,i⟩ := exists_linearIndependent ℂ (Set.range (P ∘ φ))
  have bound (k) (e : Fin k ↪ S) : k ≤ r := by
    have y (j) : ∃ z, P (φ z) = (e j : B) := a (e j).property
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
    have p : (Submodule.span ℂ (Set.range φ) : Set E) ⊆ P ⁻¹' (T : Set B) := by
      intro z hz
      change P z ∈ Submodule.span ℂ S
      erw [b,Set.range_comp,← Submodule.map_span P.toLinearMap]
      exact ⟨z,hz,rfl⟩
    apply Submodule.eq_top_iff'.mpr
    intro z
    obtain ⟨v,rfl⟩ := h z
    exact closure_minimal p (T.closed_of_finiteDimensional.preimage P.continuous) (u v)
  have g : Function.Surjective T.subtype :=
    fun z => ⟨⟨z,by rw [x];trivial⟩,rfl⟩
  refine ⟨FiniteDimensional.of_surjective T.subtype g,?_⟩
  have j : Module.finrank ℂ T = Fintype.card S := by
    have a := finrank_span_eq_card i
    rw [Subtype.range_coe] at a
    exact a
  rw [x,finrank_top] at j
  exact j.le.trans k

theorem Theory.invariant_bound [CompleteSpace E] (t : Theory l A φ) (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (p : 0 < d) (v : 0 < μ) :
    FiniteDimensional ℂ (fixedSpace A) ∧ Module.finrank ℂ (fixedSpace A) ≤ d^2 := by
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  let P := (fixedSpace A).orthogonalProjectionOnto
  have u : Function.Surjective P := fun z =>
    ⟨z,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z⟩
  refine finite_image P u t.products.dense ?_
  intro k h W g
  obtain ⟨b,y,w⟩ := dependent_mod_invariants t f a p v h W
  have e : P (∑ i, b i • φ (W i)) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    ((Submodule.mem_orthogonal _ _).mpr (fun x hx => w x ((fixed_iff _).mp hx)))
  simp only [map_sum,map_smul] at e
  have j : b = 0 := funext (Fintype.linearIndependent_iff.mp g b e)
  simp [j] at y

#print axioms finite_image
#print axioms Theory.invariant_bound

end YMCS.Marked.InfiniteBox
