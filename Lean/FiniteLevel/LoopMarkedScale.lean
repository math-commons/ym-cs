import LoopMarkedLift

/-!
# Repricing the high radius and the entire site budget by a common divisor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

variable (P : Parameters) {D : ℝ}

lemma simultaneous {r C x a : ℝ} (p : 0 < r) (q : 0 < a) :
    (C/a) * x / (r/a) = C*x/r := by field_simp

def shrink (h : 1 ≤ D) (k : D ≤ P.C) : Parameters where
  t := P.t
  r := P.r/D
  u := P.u
  δ := P.δ
  C := P.C/D
  tp := P.tp
  rp := div_pos P.rp (zero_lt_one.trans_le h)
  tu := P.tu
  td := P.td
  hc := (one_le_div (zero_lt_one.trans_le h)).mpr k
  tiny := by rw [simultaneous P.rp (zero_lt_one.trans_le h)]; exact P.tiny
  ball := by rw [simultaneous P.rp (zero_lt_one.trans_le h)]; exact P.ball

variable (h : 1 ≤ D) (k : D ≤ P.C)

lemma shrink_spare (s : Spare P) : Spare (shrink P h k) := by
  refine ⟨s.step,?_⟩
  change 6 * (P.C / D * P.δ / (P.r / D)) ≤ 1/4
  rw [simultaneous P.rp (zero_lt_one.trans_le h)]
  exact s.ball

variable {ι α : Type} (V : Input ι α Colour.Triple ℂ)

lemma shrink_charge (i : α) : V.charge (shrink P h k) i ≤ V.charge P i / D := by
  have a : 0 < D := zero_lt_one.trans_le h
  have p : D ≤ D^(V.p i) := by simpa using pow_le_pow_right₀ h (V.pos i)
  rw [Input.charge,Input.charge,shrink]
  simp only [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (V.charge_nn P i) a p

lemma shrink_price (f : Finset α) (W : α → ℝ) (w : ∀ i, 0 ≤ W i) :
    (∑ i ∈ f, W i * V.charge (shrink P h k) i) ≤
      (∑ i ∈ f, W i * V.charge P i) / D := by
  rw [Finset.sum_div]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (shrink_charge P h k V i)
    (w i)).trans_eq (mul_div_assoc _ _ _).symm

theorem shrink_row [LinearOrder ι] (r : Row V P) : Row V (shrink P h k) := by
  intro f x
  refine (shrink_price P h k V _ (fun i => Real.exp (8*(V.S i).card))
    (fun _ => (Real.exp_pos _).le)).trans ?_
  exact div_le_div_of_nonneg_right (r _ _) (zero_le_one.trans h)

#print axioms simultaneous
#print axioms shrink_spare
#print axioms shrink_charge
#print axioms shrink_price
#print axioms shrink_row
end YMCS.Torus.WilsonLoop.Marked
