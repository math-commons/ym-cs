import ParitySignPair
/-!
# A finite average of bounded rank-one tests
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]

def sign (s : ι → Bool) (i : ι) : ℝ := if s i then 1 else -1

omit [Fintype ι] in
lemma sign_abs (s : ι → Bool) (i : ι) : |sign s i| = 1 := by
  unfold sign
  split <;> norm_num

def count (ι : Type) [Fintype ι] := (Fintype.card (ι → Bool) : ℝ)

lemma count_pos (ι : Type) [Fintype ι] : 0 < count ι := by
  unfold count
  positivity

theorem orthogonal (i j : ι) :
    (∑ s : ι → Bool, sign s i * sign s j) = if i = j then count ι else 0 := by
  by_cases e : i = j
  · subst j
    have a (s : ι → Bool) : sign s i * sign s i = 1 := by
      unfold sign
      split <;> norm_num
    simp [a,count]
  rw [if_neg e]
  let f := fun s : ι → Bool => fun k => if k = i then !(s k) else s k
  have inv : Function.Involutive f := by
    intro s
    funext k
    by_cases h : k = i <;> simp [f,h]
  have r : (∑ s : ι → Bool, sign s i * sign s j) =
      ∑ s : ι → Bool, -(sign s i * sign s j) := by
    refine Fintype.sum_equiv (Equiv.ofBijective f inv.bijective) _ _ ?_
    intro s
    change _ = -(sign (f s) i * sign (f s) j)
    cases h : s i <;> cases k : s j <;> simp [sign,f,Ne.symm e,h,k]
  rw [sum_neg_distrib] at r
  linarith

def act (K : ι → ι → ℝ) (s : ι → Bool) (i : ι) := ∑ j, K i j * sign s j

lemma bounded {K : ι → ι → ℝ} {R : ℝ} (h : ∀ i, ∑ j, |K i j| ≤ R)
    (s : ι → Bool) (i : ι) : |act K s i| ≤ R := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,sign_abs,mul_one]
  exact h i

theorem recover (a : ι → ℝ) (j : ι) :
    (∑ s : ι → Bool, sign s j * ∑ i, sign s i * a i) = count ι * a j := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,orthogonal,ite_mul]

theorem representation (K : ι → ι → ℝ) (a b : ι → ℝ) :
    (∑ s : ι → Bool, (∑ i, act K s i * a i) * (∑ i, sign s i * b i)) =
    count ι * ∑ i, ∑ j, a i * b j * K i j := by
  simp only [act,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [show ∀ s : ι → Bool, K i j * sign s j * a i * (∑ k, sign s k * b k) =
      (K i j * a i) * (sign s j * ∑ k, sign s k * b k) from fun s => by ring]
  rw [← mul_sum,recover]
  ring

#print axioms orthogonal
#print axioms representation
end Signs
end YMCS.Curvature.Block.Matching
end
