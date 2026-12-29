import RepeatScalar
import RepeatSheet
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

def decayRate := -log ratio/8
def bill (k : ℤ) := 8*k.natAbs*(1-ratio)⁻¹
lemma decayRate_pos : 0 < decayRate :=
  div_pos (neg_pos.mpr (Real.log_neg ratio_pos ratio_lt)) (by norm_num)
lemma bill_nn (k : ℤ) : 0 ≤ bill k := by
  have := sub_pos.mpr ratio_lt
  unfold bill
  positivity

lemma fall (p : 4 ≤ m) :
    ratio^(m/4) ≤ exp (-decayRate*m) := by
  have t : (m:ℝ) ≤ 8*((m/4:ℕ):ℝ) := by exact_mod_cast (show m ≤ 8*(m/4) by omega)
  rw [← Real.exp_log (pow_pos ratio_pos (m/4)),Real.log_pow,Real.exp_le_exp,decayRate]
  linarith only [mul_le_mul_of_nonpos_right t (Real.log_neg ratio_pos ratio_lt).le]

lemma Sheets.bound (d₀ : Sheets U V) (h : Tall (2*n+1) M) (j : Tall (2*n+1) N)
    (p : Close width U) (q : Close width V) :
    |log ‖(1-residual U).det‖ - log ‖(1-residual V).det‖ / 2| ≤
      8*count M * ratio^n * (1-ratio)⁻¹ := by
  have a := error _ (contraction p) n
  have b := error _ (contraction q) n
  rw [WilsonBall.card_state] at a
  rw [WilsonBall.card_state,d₀.sizes,d₀.terms h j,Complex.add_re] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem Sheets.paired (d₀ : Sheets U V) (h : Tall m M) (j : Tall m N)
    (a : 4 ≤ m) (p : Close width U) (q : Close width V) (k : ℤ) (β : ℝ) :
    |log (Torus.paired β k U) - log (Torus.paired β k V) / 2| ≤
      bill k * count M * exp (-decayRate*m) := by
  have t : 2*(m/4)+1 ≤ m := by omega
  have b := d₀.bound (n := m/4) (fun i => t.trans (h i)) (fun i => t.trans (j i)) p q
  rw [log_pair p,log_pair q,d₀.cost,d₀.sizes]
  rw [show -(β*energy U) + (k.natAbs:ℝ) * log ‖(1-residual U).det‖ -
      8*k.natAbs*count M * log (1/5) -
      (-(β*(energy U+energy U)) + k.natAbs * log ‖(1-residual V).det‖ -
        8*k.natAbs*(2*count M)*log (1/5))/2 =
      k.natAbs*(log ‖(1-residual U).det‖ - log ‖(1-residual V).det‖ / 2) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have g := count_pos M
  refine (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fall a)
    (mul_nonneg (bill_nn k) g.le))
  exact le_of_eq (by unfold bill; ring)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
