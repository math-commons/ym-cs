import TerminalTube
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

theorem Local.floor (e : Local Y B v L H) (g : Y.good) (w : Y.Regular) (y : Y.live 1)
    (n : 48*count M ≤ B*S) (r : ∀ V, energy V ≤ S → Y.a V ≠ 0)
    (h : 1 ≤ u) (b : B = u^2) :
    ‖Y.a 1‖ * exp (floorLog M e.C e.d e.D u - (e.K*S+e.J)/B) ≤ Y.mass := by
  have f : exp (-e.D - 3 * log u) ≤ ∫ z, ball ((u⁻¹)^2) z ∂haar := by
    rw [ball_test]; exact e.prices.lower u h
  let m := 2 * Fintype.card (Site M) + 1
  have j := tree_lower e.laws.width (weight_ball _) ((exp_pos _).trans_le f)
    Y.ia.norm (fun V => norm_nonneg _) (fun k V => congrArg norm (w.a.inv k V))
    (fun _ z => e.tube g y n r h b z)
  refine le_trans ?_ j
  rw [floorLog,add_sub_right_comm,exp_add,← mul_assoc,neg_mul,
    show 2*count M + 1 = (m:ℝ) by unfold m count; push_cast; rfl,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le f m)
    (mul_nonneg (norm_nonneg _) (exp_pos _).le)

theorem Envelope.unweighted (v : Wide M) (a : Prices c D)
    (e : Envelope F B r C (t+2*c^2) d) (h : 1 ≤ u) (b : B = u^2)
    (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M)) (q : 0 ≤ t) :
    (∫ U, F U ∂prior M) ≤ F 1 * exp (roofLog M C D u) := by
  have x := e.upper v a h b p m
  refine (integral_mono m x.1 (fun U => le_mul_of_one_le_right (p U)
    (one_le_exp_iff.mpr ?_))).trans x.2
  exact mul_nonneg (mul_nonneg q (b.symm ▸ sq_nonneg u)) (energy_nonneg U)

end
end YMCS.Torus.Vacuum.Forest
