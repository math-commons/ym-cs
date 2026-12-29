import WickSelection

/-!
# Exact surviving Wick sum for the mixed clover at any number of pairs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

def coefficient := 3*strength^2

lemma coefficient_pos : 0 < coefficient := mul_pos (by norm_num) (sq_pos_of_pos strength_pos)

def prediction (s : Layout m) (R : ℝ) := ∑ q : Matching m, term s q R

lemma leading_sum (m : ℕ) : ∑ q : Matching m, leading q = coefficient^m := by
  have z : ∑ q ∈ univ.image (aligned (m:=m)), leading q =
      ∑ q : Matching m, leading q := by
    apply sum_subset (subset_univ _)
    exact fun _ _ u => Classical.byContradiction fun w => u (aligned_of_live w)
  rw [← z,sum_image (aligned_inj m).injOn]
  simp only [aligned_term,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,coefficient,mul_pow (3:ℝ)]
  norm_num

theorem spatial {s : Layout m} (g : Function.Injective s) :
    Tendsto (prediction s) atTop (𝓝 (coefficient^m)) := by
  rw [← leading_sum]
  exact tendsto_finsetSum univ fun q _ => term_limit g q

def center : Layout 1 := fun _ => (0,0)

lemma single (R : ℝ) : prediction center R = coefficient := by
  have v := spatial (s:=center) (fun _ _ _ => Subsingleton.elim _ _)
  rw [pow_one] at v
  apply tendsto_nhds_unique (f:=prediction center) (l:=atTop) _ v
  refine tendsto_const_nhds.congr fun x => ?_
  unfold prediction
  refine sum_congr rfl fun q _ => ?_
  unfold term
  exact prod_congr rfl fun a _ => by simp [line,center]

#print axioms coefficient_pos
#print axioms leading_sum
#print axioms spatial
#print axioms single

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
