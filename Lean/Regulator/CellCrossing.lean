import CellAxes
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

def crossing {n : ℕ} (x y : ZMod n) : ℂ := if x.val+y.val < n then 1 else -1

lemma across {n : ℕ} [NeZero n] (x v : ZMod n) :
    crossing x v * (if (x+v).val+1 = n then -1 else 1) =
      (if x.val+1 = n then -1 else 1) * crossing (x+1) v := by
  have h := x.val_lt
  have q := v.val_lt
  have a : (x+1).val = if x.val+1 < n then x.val+1 else 0 := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show x.val+1 = n by omega,Nat.mod_self]
  have b : (x+v).val = if x.val+v.val < n then x.val+v.val else x.val+v.val-n := by
    split
    · exact ZMod.val_add_of_lt ‹_›
    · exact ZMod.val_add_of_le (by omega)
  unfold crossing
  rw [a,b]
  split_ifs <;> first | omega | norm_num

def phase (v x : Site N) := ∏ i, crossing (x i) (v i)
lemma phase_sq (v x : Site N) : phase v x * phase v x = 1 := by
  rw [phase,← prod_mul_distrib]
  refine prod_eq_one fun _ _ => ?_
  unfold crossing
  split <;> simp

lemma phase_real (v x : Site N) : star (phase v x) = phase v x := by
  simp only [phase,Complex.star_def,map_prod]
  refine prod_congr rfl fun _ _ => ?_
  unfold crossing
  split <;> simp

lemma through (v x : Site N) (i : Axis) :
    phase v x * seam (x+v) i = seam x i * phase v (step x i) := by
  have t : ∏ k ∈ univ.erase i, crossing (step x i k) (v k) =
      ∏ k ∈ univ.erase i, crossing (x k) (v k) := by
    refine prod_congr rfl fun k q => ?_
    simp [step,(mem_erase.mp q).1]
  rw [phase,phase,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun k =>
    crossing (step x i k) (v k)) (mem_univ i),t,mul_right_comm]
  simp only [seam,Pi.add_apply,step,Pi.single_eq_same,across,mul_assoc]

end Rigid

end
end YMCS.Torus
