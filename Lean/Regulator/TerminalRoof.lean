import TerminalFloor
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

lemma recovered {x a b R : ℝ} (h : 0 < x) (e : (x-a)/x ≤ exp (-R))
    (d : exp (-R) ≤ 1/2) (w : a ≤ b) : x ≤ b * 2 := by
  linarith only [(div_le_iff₀ h).mp (e.trans d),w]

theorem Local.roof (e : Local Y B v L H) (i : Grid p W X Y B)
    (d : exp (-(p.d*B)) ≤ 1/2) (h : 1 ≤ u) (b : B = u^2) :
    W.scale Y ≤ ‖Y.a 1‖ * (exp (roofLog M e.C e.D u) * 2) := by
  have a := (i.physical.run.pairs i.good).1
  have j := recovered i.positive.1 i.saved.1 d (e.laws.pure.unweighted e.laws.width e.prices h b
    (fun U => (a U).left) Y.ie e.strength.le)
  have k := recovered i.positive.2 i.saved.2 d (e.laws.pair.unweighted e.laws.width e.prices h b
    (fun U => (a U).right) Y.ip e.strength.le)
  rw [mul_assoc] at j k
  have m := mul_le_mul j k i.positive.2.le (i.positive.1.trans_le j).le
  rw [mul_mul_mul_comm,← sq] at m
  rw [Laws.scale,Laws.reference,Laws.norm_eq i.live,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sqrt_le_sqrt m).trans_eq ?_) (exp_pos _).le
  rw [sqrt_mul (mul_nonneg i.live.2.1.le i.live.2.2.le),sqrt_sq (by positivity)]

end
end YMCS.Torus.Vacuum.Forest
