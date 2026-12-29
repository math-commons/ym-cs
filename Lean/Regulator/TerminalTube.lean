import UncutExterior
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
variable {p : Budget} {K J H L v : ℝ} {U : Field M}

theorem in_energy (h : 1 ≤ u) (b : B = u^2) (n : 48*count M ≤ B*S)
    (k : 0 < allLinks (ball ((u⁻¹)^2)) U) : energy U ≤ S := by
  refine (all_low U k).1.trans ?_
  have j := zero_lt_one.trans_le h
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← b,mul_comm S]
  exact n

theorem restore_modulus (y : Y.live 1) (u : Y.live U) (a : 0 < B) (e : Centered Y B K J)
    (k : 0 ≤ K) (m : energy U ≤ S)
    (v : Y.e 1 * exp (-A) ≤ Y.e U) (w : Y.p 1 * exp (-A) ≤ Y.p U) :
    ‖Y.a 1‖ * exp (-A-(K*S+J)/B) ≤ ‖Y.a U‖ := by
  have d := log_le_log (mul_pos y.2.1 (exp_pos _)) v
  have p := log_le_log (mul_pos y.2.2 (exp_pos _)) w
  rw [log_mul y.2.1.ne' (exp_pos _).ne',log_exp] at d
  rw [log_mul y.2.2.ne' (exp_pos _).ne',log_exp] at p
  have h : Y.loss 1 - Y.loss U ≤ (K*S+J)/B := by
    rw [le_div_iff₀ a]
    linarith only [(abs_le.mp (e U u)).1,mul_le_mul_of_nonneg_left m k]
  unfold Laws.loss at h
  have x := norm_pos_iff.mpr y.1
  apply (log_le_log_iff (mul_pos x (exp_pos _)) (norm_pos_iff.mpr u.1)).mp
  rw [log_mul x.ne' (exp_pos _).ne',log_exp]
  linarith only [h,d,p]

theorem Local.tube (e : Local Y B v L H) (g : Y.good) (y : Y.live 1)
    (n : 48*count M ≤ B*S) (r : ∀ V, energy V ≤ S → Y.a V ≠ 0)
    (h : 1 ≤ u) (b : B = u^2) (k : 0 < allLinks (ball ((u⁻¹)^2)) U) :
    ‖Y.a 1‖ * exp (-((e.C+48*e.d)*count M) - (e.K*S+e.J)/B) ≤ ‖Y.a U‖ := by
  have m := in_energy h b n k
  exact restore_modulus y (Laws.alive g (r U m)) e.pos e.centered e.nn m
    (by simpa only [neg_mul] using e.laws.pure.tube e.laws.upper h b e.laws.size y.2.1.le U k)
    (by simpa only [neg_mul] using e.laws.pair.tube e.laws.upper h b e.laws.size y.2.2.le U k)

end
end YMCS.Torus.Vacuum.Forest
