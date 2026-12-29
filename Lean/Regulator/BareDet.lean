import BareOperator
import BareResolvent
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
namespace WilsonBall
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}


lemma rowBill_pos : 0 < rowBill :=
  mul_pos (mul_pos siteBill_pos (exp_pos _)) (WilsonFree.price_pos (by norm_num))

lemma card_state (M : Shape) : (Fintype.card (State M):ℝ) = 4*count M := by
  simp only [State,Fintype.card_prod,Color,Spin,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,count]
  ring

lemma det_norm (k : ℤ) (U : Field M) :
    ‖determinant k U‖ = ‖(dirac U).det‖ ^ k.natAbs := by
  rw [determinant,norm_pow]
  split
  · rw [norm_star]
  · rfl

theorem bare_upper (w : Warrant r K) (U : Field M) :
    ‖(dirac U).det‖ ≤ ‖(dirac (1:Field M)).det‖ * exp (rowBill*K*(4*count M)) := by
  let n := Fintype.card (State M)
  have p := rowBill_pos
  have z := w.bound
  calc
    _ ≤ rowBill^n := row_determinant _ (uniform_row U)
    _ ≤ ‖(dirac (1:Field M)).det‖ * K^n * rowBill^n :=
      le_mul_of_one_le_left (by positivity) (free_bill w M)
    _ = ‖(dirac (1:Field M)).det‖ * (rowBill*K)^n := by rw [mul_assoc,mul_comm rowBill,mul_pow]
    _ ≤ ‖(dirac (1:Field M)).det‖ * (exp (rowBill*K))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) n) (norm_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul,show (n:ℝ) = _ from card_state M,mul_comm (4*count M)]

def factor (k : ℤ) (K : ℝ) := 8*k.natAbs*rowBill*K

theorem wilson_bound (k : ℤ) :
    ∃ z, 0 ≤ z ∧ ∀ {M : Shape} (U : Field M),
      ‖determinant k U‖^2 ≤ ‖determinant k (1:Field M)‖^2 * exp (z*count M) := by
  obtain ⟨r,K,e⟩ := uniform_propagator
  have p := rowBill_pos
  have v := e.bound
  refine ⟨factor k K,by unfold factor; positivity,?_⟩
  intro M U
  rw [det_norm,det_norm]
  refine (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) (bare_upper e U) k.natAbs) 2).trans_eq ?_
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  unfold factor
  push_cast
  ring_nf

end WilsonBall

end
end YMCS.Torus.Vacuum.Forest
