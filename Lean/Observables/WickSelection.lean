import WickEdges

/-!
# Eliminating all nonlocal and mismatched Wick contractions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

lemma aligned_of_live {q : Matching m} (h : leading q ≠ 0) :
    q ∈ univ.image (aligned (m:=m)) := by
  let f := q.val.2
  have i : Function.Involutive f := q.property.1
  have t (a : Leg m) (g : first a (f a)) : f a = other a := by
    by_contra e
    exact h (prod_eq_zero (mem_univ a) ((if_pos g).trans (if_neg e)))
  have y (a : Leg m) : f a = other a := by
    by_cases g : first a (f a)
    · exact t a g
    have e : first (f a) a := not_not.mp (mt (opposite (q.property.2.1 a)).mpr g)
    have v := t (f a) (by rw [i];exact e)
    rw [i] at v
    exact (congrArg other v).trans (other_other _) |>.symm
  refine mem_image.mpr ⟨fun j => q.val.1 j false,mem_univ _,Subtype.ext (Prod.ext ?_ (funext y).symm)⟩
  funext j b
  cases b
  · rfl
  have z := q.property.2.2 (j,false,false)
  change q.val.1 j false = q.val.1 (f (j,false,false)).1 (f (j,false,false)).2.1 at z
  rw [y] at z
  exact z

lemma aligned_term (c : Fin m → Fin 3) : leading (aligned c) = (strength^2)^m := by
  rw [leading,Fintype.prod_prod_type]
  have v (i : Fin m) :
      (∏ b : Bool × Bool, if first (i,b) ((aligned c).val.2 (i,b)) then
        weight (i,b) ((aligned c).val.2 (i,b)) else 1) = strength^2 := by
    rw [Fintype.prod_prod_type]
    simp [first,aligned,weight,other,sq]
  simp only [v,prod_const,card_univ,Fintype.card_fin]

#print axioms aligned_of_live
#print axioms aligned_term

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
