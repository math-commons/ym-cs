import CylRankLimit

/-!
# Finite dimension of the fixed space on each cylinder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}
open CommonTime (excited Active Gap)
variable {F : CommonTime.Flow E}


lemma read_quad (t : Theory l F φ) (W : Fin m → Word S) (j : ℕ) (b : Fin m → ℂ) :
    quad (atShift l W j) b = ‖F.T j (∑ i, b i • φ (W i))‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  simp only [map_sum,map_smul,t.shifts.2]
  simp only [inner_sum,sum_inner,Finset.mul_sum,inner_smul_right,
    inner_smul_left,t.products.inner]
  unfold quad atShift
  refine congrArg Complex.re (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
  ring

theorem dependent_mod_invariants (t : Theory l F φ) (f : Replicas.Profile l F₀)
    (a : Cooling F₀ S.x S.y z d μ C) (p : 0 < d) (v : 0 < μ)
    (q : d^2 < m) (W : Fin m → Word S) :
    ∃ b : Fin m → ℂ, ‖b‖ = 1 ∧ excited F (∑ i, b i • φ (W i)) := by
  obtain ⟨b,g,h⟩ := rank_combination f a p v q W
  refine ⟨b,g,orthogonal_of_decay (half_pos v) (fun j => ?_)⟩
  have e := h j
  rw [read_quad t,read_quad t,Nat.cast_zero,F.start] at e
  exact e

lemma finite_image {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : E →L[ℂ] B) (h : Function.Surjective P)
    (u : Dense (Submodule.span ℂ (Set.range φ) : Set E))
    (w : ∀ (k : ℕ), r < k → ∀ W : Fin k → Word S,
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

theorem Theory.invariant_bound [CompleteSpace E] (t : Theory l F φ) (f : Replicas.Profile l F₀)
    (a : Cooling F₀ S.x S.y z d μ C) (p : 0 < d) (v : 0 < μ) :
    FiniteDimensional ℂ (fixedSpace F) ∧ Module.finrank ℂ (fixedSpace F) ≤ d^2 := by
  haveI : IsClosed (fixedSpace F : Set E) := fixed_closed F
  haveI : CompleteSpace (fixedSpace F) := IsClosed.completeSpace_coe
  let P := (fixedSpace F).orthogonalProjectionOnto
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

#print axioms read_quad
#print axioms dependent_mod_invariants
#print axioms finite_image
#print axioms Theory.invariant_bound

end YMCS.Marked.InfiniteBox.Cylinder
