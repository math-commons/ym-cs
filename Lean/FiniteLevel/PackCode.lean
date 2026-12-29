import PackCount
/-!
# Multiplication and collection of exponential terms with the same label
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

def base (z : Cell r p → ℝ) (g : Code r p) := ∏ i, z i ^ g i

variable {z : Cell r p → ℝ} {f g : ℕ → ℝ}

lemma wt_add (a b : Code r p) : wt (a+b) = wt a + wt b := by
  simp only [wt,Pi.add_apply,Nat.mul_add,sum_add_distrib]

lemma base_add (z : Cell r p → ℝ) (a b : Code r p) :
    base z (a+b) = base z a * base z b := by
  simp only [base,Pi.add_apply,pow_add,prod_mul_distrib]

def Form (z : Cell r p → ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (a : ι → Code r p),
    (∀ i, wt (a i) = n) ∧ ∀ j : ℕ, f j = ∑ i, c i * base z (a i) ^ j

lemma Form.sub (a : Form z n f) (b : Form z n g) : Form z n (fun j => f j - g j) := by
  obtain ⟨I,hI,c,x,u,v⟩ := a
  obtain ⟨J,hJ,k,y,q,w⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim c (fun i => -k i),Sum.elim x y,?_,?_⟩
  · rintro (i|j)
    · exact u i
    exact q j
  intro j
  dsimp only
  rw [v,w,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,sub_eq_add_neg]

lemma Form.mul (a : Form z n f) (b : Form z m g) : Form z (n+m) (fun j => f j * g j) := by
  obtain ⟨I,hI,c,x,u,v⟩ := a
  obtain ⟨J,hJ,k,y,q,w⟩ := b
  refine ⟨I × J,inferInstance,fun i => c i.1*k i.2,fun i => x i.1+y i.2,
    fun i => by rw [wt_add,u,q],?_⟩
  intro j
  dsimp only
  rw [v,w,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [base_add,mul_pow]
  ring

lemma Form.div (a : Form z n f) (d : ℝ) : Form z n (fun j => f j / d) := by
  obtain ⟨I,hI,c,x,u,v⟩ := a
  refine ⟨I,hI,fun i => c i / d,x,u,?_⟩
  intro j
  dsimp only
  rw [v,sum_div]
  exact sum_congr rfl fun _ _ => mul_div_right_comm _ _ _

theorem Form.collect (a : Form z p f) (b : ∀ i, |z i| ≤ 1) : expansion (limit r p) f := by
  obtain ⟨I,hI,c,x,u,v⟩ := a
  let s := layer r p
  let C : Code r p → ℝ := fun g => ∑ i : I with x i = g, c i
  refine ⟨↥s,inferInstance,fun g => C g,fun g => base z g,?_,?_,?_⟩
  · simpa only [Fintype.card_coe] using count r p
  · intro g
    dsimp only
    rw [base,abs_prod]
    refine prod_le_one (fun _ _ => abs_nonneg _) ?_
    intro i _
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (b _)
  intro j
  dsimp only
  rw [v]
  refine Eq.trans ?_ (sum_attach s (fun g => C g * base z g ^ j)).symm
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=s) (g:=x) (fun i _ => mem_layer (u i))]
  refine sum_congr rfl fun g _ => ?_
  unfold C
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]

#print axioms wt_add
#print axioms base_add
#print axioms Form.sub
#print axioms Form.mul
#print axioms Form.div
#print axioms Form.collect
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
