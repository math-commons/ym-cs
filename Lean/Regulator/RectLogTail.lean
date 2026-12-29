import RepeatTrace
import TiltPacket
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]


def logdet (A : Matrix ι ι ℂ) := -∑' i : ℕ, summand A i

lemma exp_logdet {A : Matrix ι ι ℂ} (h : ‖A‖ ≤ ratio) :
    Complex.exp (logdet A) = (1-A).det :=
  log_rows A ratio_pos.le ratio_lt (decay h)

lemma logdet_tail (A : Matrix ι ι ℂ) (h : ‖A‖ ≤ ratio) (n : ℕ) :
    ‖logdet A + (∑ i ∈ range n, summand A i)‖ ≤
      Fintype.card ι * ratio^n * (1-ratio)⁻¹ := by
  have g := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  have r : Summable (summand A) := (g.mul_left (Fintype.card ι:ℝ)).of_norm_bounded
    (small_term h ratio_lt)
  rw [logdet,← r.sum_add_tsum_nat_add n,neg_add,add_right_comm,neg_add_cancel,zero_add,norm_neg]
  have a := g.mul_left ((Fintype.card ι:ℝ)*ratio^n)
  rw [← tsum_geometric_of_lt_one ratio_pos.le ratio_lt,← tsum_mul_left]
  have b := (r.comp_injective (show Function.Injective (fun i : ℕ => i+n) from
    fun _ _ t => Nat.add_right_cancel t)).norm
  refine (norm_tsum_le_tsum_norm b).trans (Summable.tsum_le_tsum ?_ b a)
  intro i
  exact (small_term h ratio_lt (i+n)).trans_eq (by rw [Nat.add_comm,pow_add,mul_assoc])

end Repeated

end
end YMCS.Torus.Vacuum.Forest
