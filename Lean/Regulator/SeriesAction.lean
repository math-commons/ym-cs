import AbsoluteComposition

open Finset
namespace YMCS.AbsoluteComposition
open AbsoluteSeries SpatialCost UniformSpace
open scoped Classical
noncomputable section

variable {X J Z : Type*} (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1)

lemma word (m : X →₀ ℕ) : ∏ z ∈ slots m, T z.1 = m.prod (fun a n => T a ^ n) := by
  simp [slots,prod_sigma,Finsupp.prod]

lemma acts (m : X →₀ ℕ) (c : ℂ) :
    subst (atom m c) T = atom 0 c * m.prod (fun a n => T a ^ n) := by
  rw [subst,tsum_eq_single m]
  · simp [block,word,readAtom]
  · intro n hn
    rw [block,readAtom,if_neg (Ne.symm hn),atom,AddMonoidAlgebra.single_zero,
      Completion.coe_zero,zero_mul]

lemma atom_add (m : J →₀ ℕ) (a b : ℂ) :
    atom m (a+b) = atom m a + atom m b := by
  rw [atom,atom,atom,AddMonoidAlgebra.single_add,Completion.coe_add]

include h
theorem exists_action (F : Series X) :
    Summable (block F T) ∧ ‖subst F T‖ ≤ ‖F‖ := by
  have bound (m : X →₀ ℕ) : ‖block F T m‖ ≤ ‖entry m F‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_atom]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (Finset.norm_prod_le _ _).trans (prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => h _))
  exact ⟨(absolute F).1.of_norm_bounded bound,
    (tsum_of_norm_bounded (absolute F).1.hasSum bound).trans (absolute F).2⟩

def action (h : ∀ i, ‖T i‖ ≤ 1) : Series X →+ Series J where
  toFun F := subst F T
  map_zero' := norm_le_zero_iff.mp (by simpa only [norm_zero] using (exists_action T h 0).2)
  map_add' F G := by
    rw [subst,subst,subst,← (exists_action T h F).1.tsum_add (exists_action T h G).1]
    simp only [block,AbsoluteSeries.add,atom_add,add_mul]

theorem continuous_action : Continuous (action T h) :=
  (AddMonoidHomClass.lipschitz_of_bound _ 1 fun F => by
    rw [one_mul]; exact (exists_action T h F).2).continuous

end
end YMCS.AbsoluteComposition
