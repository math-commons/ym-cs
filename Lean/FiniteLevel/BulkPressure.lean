import BulkLimit
/-!
# One bulk log modulus for all rectangular periodic seam geometries
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open LatticePaths

namespace BulkFree

lemma decay {n : ℕ} {m : ℝ} (h : m ≤ 4*((n:ℝ)+1)) :
    (49/50:ℝ)^(n+1) ≤ exp (-slow*m) := by
  have a : (49/50:ℝ) ≤ exp (-4*slow) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    norm_num [slow,tailRate,rate]
  refine (pow_le_pow_left₀ (by norm_num) a (n+1)).trans ?_
  rw [← Real.exp_nat_mul,Nat.cast_succ,Real.exp_le_exp]
  nlinarith [slow_pos]

def volume (M : Shape) : ℝ := Fintype.card (Site M)
def residual (M : Shape) (m : ℝ) := volume M * exp (-slow*m)

lemma volume_nn (M : Shape) : 0 ≤ volume M := Nat.cast_nonneg _
lemma residual_nn (M : Shape) (m : ℝ) : 0 ≤ residual M m :=
  mul_nonneg (volume_nn _) (exp_pos _).le

lemma size_volume (M : Shape) : size M = 4 * volume M := by
  simp only [size,State,Fintype.card_prod,Color,Spin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,volume]
  ring

theorem finite_pressure {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ)) :
    |freeLog N - pressure * volume N| ≤ 200 * residual N m := by
  obtain ⟨n,p,q⟩ := depth h
  have z := (finite_bound p).trans (mul_le_mul_of_nonneg_left (decay q)
    (by norm_num : (0:ℝ) ≤ 50))
  rw [Real.dist_eq] at z
  have e : freeLog N - pressure * volume N = (datum N - perState) * size N := by
    rw [sub_mul,datum,div_mul_cancel₀ _ (size_positive N).ne',pressure,size_volume]
    ring
  rw [e,abs_mul,abs_of_pos (size_positive N)]
  refine (mul_le_mul_of_nonneg_right z (size_positive N).le).trans_eq ?_
  rw [size_volume,residual]
  ring

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.decay
#print axioms LocalDet.BulkFree.volume_nn
#print axioms LocalDet.BulkFree.residual_nn
#print axioms LocalDet.BulkFree.size_volume
#print axioms LocalDet.BulkFree.finite_pressure

end FiveBox
end YMCS.Marked.FiniteLevel
