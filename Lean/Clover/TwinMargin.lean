import TwinPolyCost
/-!
# Explicit exponential slack after the polynomial cost
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


theorem margin (M : Shape) {σ : ℝ} (hb : 1 ≤ β) (hs : 1024 ≤ S)
    (hp : 0 ≤ σ)
    (q : (Fintype.card (SlotE M):ℝ) * Probe.linkCost 1 σ β ≤ S/32) :
    ∃ r : ℕ, 0 < r ∧ penalty M β r ≤ exp (S/32) := by
  let E := (Fintype.card (SlotE M):ℝ)
  have a : 1 ≤ E := by unfold E; exact_mod_cast (show 1 ≤ Fintype.card (SlotE M) from Fintype.card_pos)
  have b : 0 < β := zero_lt_one.trans_le hb
  have x : 0 < E := zero_lt_one.trans_le a
  obtain ⟨r,h,v⟩ := choice M b.le
  refine ⟨r,h,v.trans ?_⟩
  have d : 0 ≤ log β := log_nonneg hb
  have y : 1 ≤ β*E := one_le_mul_of_one_le_of_one_le hb a
  have z : 36 ≤ exp 7 := by
    have o : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) o 7
    rw [← Real.exp_nat_mul] at t
    norm_num at t
    linarith
  have t : 2*(loadN M β + 2) ≤ exp 7*(β*E) := by
    change 2*(β*E*π^2+2) ≤ _
    have c : π^2 ≤ 16 := by nlinarith only [pi_pos,pi_lt_four]
    nlinarith only [y,mul_le_mul_of_nonneg_left c (zero_le_one.trans y),
      mul_le_mul_of_nonneg_right z (zero_le_one.trans y)]
  apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans
  have k : E*(σ+1+1+12*log β) ≤ S/32 := q
  have z₁ : E+log β ≤ S/64 := by
    nlinarith only [k,d,mul_nonneg x.le hp,mul_le_mul_of_nonneg_right a d]
  have w : 7+(log β+log E)+1 ≤ S/32 := by
    linarith only [hs,z₁,Real.log_le_sub_one_of_pos x]
  simpa only [Real.exp_add,Real.exp_log b,Real.exp_log x] using Real.exp_le_exp.mpr w

#print axioms margin

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
