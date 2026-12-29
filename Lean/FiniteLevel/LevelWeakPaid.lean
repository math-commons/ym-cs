import LevelWeakRows
/-!
# The quadratic row test for the conditioned Gaussian deletion theorem
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
variable [Fintype α]

lemma roots (small : ∀ i, row T i ≤ 1/1048576) (G : Finset (Owners T)) (e : ι) :
    (∑ w ∈ G with e ∈ T.S w.1, cost T w) ≤ 1 := by
  refine le_trans ?_ (rows T small G e)
  apply sum_le_sum
  intro w _
  have h : 1 ≤ ((T.S w.1).card : ℝ) := by
    exact_mod_cast (T.some w.1).card_pos
  exact le_mul_of_one_le_left (cost_nn _ _) h

variable [LinearOrder ι] [Fintype ι] [BorelSpace E]

def paid (hr : 0 < r) (small : ∀ i, row T i ≤ 1/1048576) : Test (data T hr) where
  u := 1/1048576
  z := 1/1048576
  C := 1
  v := cost T
  hu := by norm_num
  hz := by norm_num
  hc := le_rfl
  hv := cost_nn T
  slot _ := le_rfl
  tag _ := rfl
  bound w := by
    change 4^(T.S w.1).card*T.B w.1 ≤ cost T w * (1^2*(1/1048576))
    unfold cost
    exact le_of_eq (by ring)
  unit _ h := by obtain ⟨x,rfl⟩ := h; exact le_max_left _ _
  rel := le_rfl
  size := by norm_num
  max := by norm_num
  rows F e := by
    refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) (roots T small F e)
    ext w
    simp only [mem_filter,data]
  roots F e := by
    refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) (rows T small F e)
    ext w
    simp only [mem_filter,data]

#print axioms roots
#print axioms paid

end Weak

end YMCS.Level.PureGuard
