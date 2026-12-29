import RateNewton

/-!
# Sorting makes the power sum decoder single valued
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

lemma Sorted.le (u : Sorted a) (v : Sorted b) (e : moments a = moments b) (j : Fin m) :
    a j ≤ b j := by
  by_contra! y
  let f : ℝ → ℝ := fun x => if a j ≤ x then 1 else 0
  have g : ∑ i, f (b i) < ∑ i, f (a i) := by
    refine sum_lt_sum (fun i _ => ?_) ⟨j,mem_univ _,?_⟩
    · rcases le_total i j with p|p
      · rw [show f (a i) = 1 from if_pos (u.down p)]
        unfold f
        split <;> norm_num
      rw [show f (b i) = 0 from if_neg (not_le_of_gt ((v.down p).trans_lt y))]
      unfold f
      split <;> norm_num
    simp [f,y.not_ge]
  exact g.ne (moments_test e f).symm

lemma Sorted.unique (u : Sorted a) (v : Sorted b) (e : moments a = moments b) : a = b :=
  funext fun i => le_antisymm (u.le v e i) (v.le u e.symm i)

lemma Sorted.compact (m : ℕ) : IsCompact {a : Fin m → ℝ | Sorted a} := by
  have t : IsClosed {a : Fin m → ℝ | Sorted a} := by
    have e : {a : Fin m → ℝ | Sorted a} =
        {a | ∀ i j, i ≤ j → a j ≤ a i} ∩ Set.Icc (0:Fin m → ℝ) 1 := by
      ext a
      exact ⟨fun p => ⟨fun _ _ h => p.down h,fun i => (p.unit i).1,fun i => (p.unit i).2⟩,
        fun p => ⟨fun i j => p.1 i j,fun i => ⟨p.2.1 i,p.2.2 i⟩⟩⟩
    rw [e]
    refine IsClosed.inter ?_ isClosed_Icc
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply j) (continuous_apply i)
  exact (isCompact_Icc (a:=(0:Fin m → ℝ)) (b:=1)).of_isClosed_subset t
    fun _ p => ⟨fun i => (p.unit i).1,fun i => (p.unit i).2⟩

lemma moments_cont (m : ℕ) : Continuous (moments (m:=m)) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => (continuous_apply _).pow _

#print axioms Sorted.le
#print axioms Sorted.unique
#print axioms Sorted.compact
#print axioms moments_cont

end YMCS.Marked.Corner.Clover.Rate
