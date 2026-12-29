import RateRows

/-!
# Finite recovery of an ordered list including repeated and zero entries
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

def moments (a : Fin m → ℝ) : Fin m → ℝ := fun j => ∑ i, a i ^ (j.val+1)

def extend (a : Fin m → ℝ) (k : ℕ) : ℝ := if e : k < m then a ⟨k,e⟩ else 0

lemma extend_sum (a : Fin m → ℝ) (k : ℕ) :
    Five.Exterior.power (extend a) (range m) k = ∑ i, a i ^ k := by
  rw [Five.Exterior.power,Finset.sum_range]
  exact sum_congr rfl fun i _ => by simp [extend]

lemma moments_all (e : moments a = moments b) (k : ℕ) :
    ∑ i, a i ^ k = ∑ i, b i ^ k := by
  by_cases y : k = 0
  · simp [y]
  rw [← extend_sum,← extend_sum]
  apply recover_finite _ _ _ _ k (by omega)
  intro j u v
  rw [card_range] at v
  have p := congrFun e ⟨j-1,by omega⟩
  simp only [moments,Nat.sub_add_cancel u] at p
  rwa [extend_sum,extend_sum]

def repeats (a : Fin m → ℝ) (x : ℝ) := ((univ.filter fun i => a i = x).card:ℝ)

lemma group_sum (p : univ.image a ⊆ S₀) (f : ℝ → ℝ) :
    ∑ i, f (a i) = ∑ x ∈ S₀, repeats a x * f x := by
  have u (i : Fin m) (e : i ∈ univ) : a i ∈ S₀ := p (mem_image_of_mem _ e)
  rw [← sum_fiberwise_of_maps_to u]
  refine sum_congr rfl fun x _ => ?_
  rw [repeats,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ y => congrArg f (mem_filter.mp y).2

lemma moments_test (e : moments a = moments b) (f : ℝ → ℝ) :
    ∑ i, f (a i) = ∑ i, f (b i) := by
  let S := univ.image a ∪ univ.image b
  have x : univ.image a ⊆ S := subset_union_left
  have y : univ.image b ⊆ S := subset_union_right
  have d : Set.EqOn (repeats a) (repeats b) S := by
    apply monoSum_eq
    intro j _
    exact (group_sum x (fun z => z^j)).symm.trans ((moments_all e j).trans
      (group_sum y (fun z => z^j)))
  rw [group_sum x f,group_sum y f]
  exact sum_congr rfl fun i v => congrArg (· * f i) (d v)

#print axioms extend_sum
#print axioms moments_all
#print axioms group_sum
#print axioms moments_test

end YMCS.Marked.Corner.Clover.Rate
