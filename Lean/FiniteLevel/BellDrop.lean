import BellCapacity
/-!
# An extensive pressure drop across a level-dependent coupling ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def jumpFactor (k : ℤ) (D : ℝ) := exp (Mirror.fee k D+2)

lemma jump_large (p : Prices 1 D) (k : ℤ) : 1 < jumpFactor k D :=
  Real.one_lt_exp_iff.mpr (by linarith [Mirror.fee_nn p k])

lemma signed_upper (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (k : ℤ) :
    value N k β ≤ (4*k.natAbs*log 26)*V N + Mirror.tileBill D (2*β) (V N) := by
  have l := strict_trace N (by linarith : 0 ≤ β) k
  rw [value,← Real.exp_le_exp,Real.exp_log l.2,Real.exp_add]
  have x : (Z N β k).re = ‖Z N β k‖ := by
    conv => rhs; rw [l.1,Complex.norm_real,Real.norm_of_nonneg l.2.le]
  rw [x]
  have v := Mirror.half_upper d p (show 4 ≤ 2*β by linarith)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (exp_pos _).le)
  change ‖Z N β k‖ ≤ exp ((4*k.natAbs*log 26)*BulkFree.volume N) * _
  rw [← Mirror.exp_price,Torus.Z,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((gauge_integrable _).const_mul _) (ae_of_all _ fun U => ?_)
  dsimp only
  rw [Torus.density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_pos _ _).le]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right
    ((Mirror.determinant_size N k).bound U) (gauge_pos β U).le

lemma signed_lower (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (k : ℤ) :
    -Mirror.pairedBill k D β (V N) ≤ value N k β := by
  have l := strict_trace N (by linarith : 0 ≤ β) k
  have t := Mirror.signed_tree d p (show 1 ≤ β by linarith) k
  rw [l.1,Complex.norm_real,Real.norm_of_nonneg l.2.le] at t
  rw [value,← Real.exp_le_exp,Real.exp_log l.2]
  exact t

lemma drop_cost (p : Prices 1 D) (k : ℤ) (l : log β ≤ V N) (b : 0 < β)
    (v : 2 ≤ V N) :
    (4*k.natAbs*log 26)*V N + Mirror.tileBill D (2*(β*jumpFactor k D)) (V N) +
      Mirror.pairedBill k D β (V N) ≤ -V N := by
  have a := Mirror.reconcile (β:=β) (V:=V N) p k (by linarith)
  have d := mul_nonneg (Mirror.fee_nn p k) (show 0 ≤ V N - 2 by linarith)
  have e := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold Mirror.tileBill at a ⊢
  rw [jumpFactor,Real.log_mul two_ne_zero (by positivity),Real.log_mul b.ne' (exp_pos _).ne',Real.log_exp]
  linarith only [a,l,d,v,mul_nonneg e (show 0 ≤ V N-1 by linarith),Mirror.fee_nn p k]

theorem drop (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 2 ≤ V N) :
    value N k (β*jumpFactor k D)-value N k β ≤ -V N := by
  have b : 0 < β := by linarith only [u.2.1]
  have y := u.2.1.trans (le_mul_of_one_le_right b.le (jump_large p k).le)
  linarith only [signed_upper u.1 p y k,signed_lower u.1 p u.2.1 k,drop_cost p k u.2.2 b v]

#print axioms jump_large
#print axioms signed_upper
#print axioms signed_lower
#print axioms drop_cost
#print axioms drop
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
