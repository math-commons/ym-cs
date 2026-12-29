import TimeSites
/-!
# The exact three types of steps, including the periodic seams
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

lemma carry (x : Site M) (i : Axis) (a b : Bool)
    (h : digit a i + 1 = (size i).val + digit b i)
    (q : ∀ j, j ≠ i → digit a j = digit b j) :
    Torus.step (lift x a) i = lift (Torus.step x i) b := by
  funext j
  by_cases z : j = i
  · subst j
    simp only [Torus.step,Pi.add_apply,Pi.single_eq_same,lift]
    rw [show x i + 1 = (↑((x i).val+1) : ZMod (M i).val) by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],ZMod.val_natCast]
    change _ = (↑((size i).val * (((x i).val+1)%(M i).val) + digit b i) :
        ZMod ((size i).val*(M i).val))
    rw [Nat.cast_add ((size i).val * (_ % _)),Cells.scale,Nat.mul_add,Nat.mul_one,
      ← Nat.cast_add,← Nat.cast_add_one,add_assoc,h,add_assoc]
    rfl
  simp [Torus.step,Pi.single_eq_of_ne z,lift,q j z]

lemma side (x : Site M) {i : Axis} (v : i ≠ 2) (b : Bool) :
    Torus.step (lift x b) i = lift (Torus.step x i) b :=
  carry x i b b (by simp [digit,size,v]) (fun _ _ => rfl)

lemma up (x : Site M) : Torus.step (lift x false) 2 = lift x true := by
  funext j
  by_cases z : j = 2
  · subst j
    simp only [Torus.step,Pi.add_apply,Pi.single_eq_same,lift,show digit true 2 = 1 by decide,
      show digit false 2 = 0 by decide,Nat.add_zero,Nat.cast_add,Nat.cast_one]
  simp [Torus.step,lift,digit,z]

lemma down (x : Site M) : Torus.step (lift x true) 2 = lift (Torus.step x 2) false :=
  carry x 2 true false (by decide) (by intro j v; simp [digit,v])

theorem sites_sum (f : Site (twice M) → ℝ) :
    ∑ x, f x = ∑ x, (f (lift x false) + f (lift x true)) := by
  rw [← (splitSite M).symm.sum_comp f,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,splitSite,Equiv.coe_fn_symm_mk,add_comm]

end Decimation

#print axioms Decimation.carry
#print axioms Decimation.side
#print axioms Decimation.up
#print axioms Decimation.down
#print axioms Decimation.sites_sum

end FiveBox
end YMCS.Marked.FiniteLevel
