import WickMatching

/-!
# Only aligned components of a vertical pair contribute in the large aspect limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

def weight (a b : Leg m) := if b = other a then -strength else 0

lemma same_column (s : Layout m) {a b : Leg m} (e : a.1 = b.1) (p : apart a b) (R : ℝ) :
    line s a b R = weight a b := by
  have h := p.resolve_left (not_not.mpr e)
  have y : (height a.2.1-height b.2.1)^2 = 1 := by
    cases u : a.2.1 <;> cases v : b.2.1 <;> norm_num [height] <;> simp [u,v] at h
  have k : b = other a ↔ a.2.2 = b.2.2 := by
    have d : b.2.1 = !a.2.1 := by
      cases u : a.2.1 <;> cases v : b.2.1 <;> simp [u,v] at h ⊢
    rw [other,Prod.ext_iff,Prod.ext_iff]
    simp [d,e,eq_comm]
  rw [line,e,sub_self,sub_self,mul_zero,parallel _ _ y,weight,if_congr k rfl rfl]

lemma edge_limit {s : Layout m} (g : Function.Injective s) {a b : Leg m} (p : apart a b) :
    Tendsto (line s a b) atTop (𝓝 (weight a b)) := by
  by_cases e : a.1 = b.1
  · exact tendsto_const_nhds.congr fun R => (same_column s e p R).symm
  have h : b ≠ other a := fun t => e (show (other a).1 = b.1 from congrArg Prod.fst t.symm)
  rw [weight,if_neg h]
  exact remote s g a b e

def term (s : Layout m) (q : Matching m) (R : ℝ) :=
  ∏ a : Leg m, if first a (q.val.2 a) then line s a (q.val.2 a) R else 1

def leading (q : Matching m) :=
  ∏ a : Leg m, if first a (q.val.2 a) then weight a (q.val.2 a) else 1

lemma term_limit {s : Layout m} (g : Function.Injective s) (q : Matching m) :
    Tendsto (term s q) atTop (𝓝 (leading q)) := by
  refine tendsto_finsetProd univ fun a _ => ?_
  by_cases b : first a (q.val.2 a)
  · simp only [if_pos b]
    exact edge_limit g (q.property.2.1 a)
  simp [b]

#print axioms same_column
#print axioms edge_limit
#print axioms term_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
