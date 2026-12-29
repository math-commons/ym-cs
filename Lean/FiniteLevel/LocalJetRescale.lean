import LocalJetTail
/-!
# Bounded changes of the Gaussian variables with matched low moments
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence MeasureTheory
open YMCS.Marked.Rows
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)

structure Shift (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] where
  scale : ℝ
  large : 1 ≤ scale
  map : E → E
  read : Measurable map
  odd : ∀ x, map (-x) = -map x
  bound : ∀ x, ‖map x‖ ≤ scale * ‖x‖

variable (q : Shift E)

lemma Shift.positive : 0 < q.scale := zero_lt_one.trans_le q.large

def changed (W : Input ι α E ℂ) (q : Shift E) : Input ι α E ℂ :=
  {W with
    coord := fun a j x => W.coord a j (q.map x) / q.scale
    meas := fun a j => ((W.meas a j).comp q.read).div_const _
    odd := fun a j x => by rw [q.odd,W.odd,neg_div]
    unit := fun a j x => by
      rw [norm_div,Real.norm_eq_abs q.scale,abs_of_pos q.positive,div_le_iff₀ q.positive,mul_comm]
      exact (W.unit a j _).trans (q.bound _)
    coeff := fun a => W.coeff a / (q.scale:ℂ) ^ (3*W.p a - W.d a)}

lemma change_charge (a : α) :
    (changed V q).charge P a ≤ V.charge P a := by
  rw [Input.charge,Input.charge]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg P.rp.le _)
  simp only [changed,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.positive]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ q.large)

def fresh (P : Parameters) (a : ℝ) (p : 0 < a) (u : a ≤ P.u) (d : a ≤ P.δ) : Parameters :=
  {P with t := a, tp := p, tu := u, td := d}

theorem changed_row [LinearOrder ι] (r : Row V P)
    {a : ℝ} (p : 0 < a) (u : a ≤ P.u) (d : a ≤ P.δ) :
    Row (changed V q) (fresh P a p u d) := by
  intro F i
  refine (sum_le_sum (s:=F.filter fun b => i ∈ V.S b) fun b _ =>
    mul_le_mul_of_nonneg_left (change_charge V P q b)
      (Real.exp_pos (8*(V.S b).card)).le).trans (r F i)

#print axioms Shift.positive
#print axioms change_charge
#print axioms changed_row

end YMCS.Curvature.Jet
