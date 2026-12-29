import AttachRows
import Occurrence
/-!
# Charging a geometric weight in total high degree in the actual enlarged row parameters
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence MeasureTheory
open YMCS.Marked.Rows
variable {ι α E : Type} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (V : Input ι α E ℂ) (P : Parameters)

def boost (V : Input ι α E ℂ) : Input ι α E ℂ :=
  {V with coeff := fun a => (2:ℂ)^(V.p a) * V.coeff a}

variable (s : Spare P)

def half : Parameters where
  t := P.t
  r := P.r/2
  u := (twice P s).u/2
  δ := P.δ
  C := 2*P.C
  tp := P.tp
  rp := half_pos P.rp
  tu := by
    change P.t ≤ max (P.u/2) _ /2
    linarith [s.step,P.tp,le_max_left (P.u/2) (P.δ/1048576)]
  td := P.td
  hc := (twice P s).hc
  tiny := by
    rw [show 2*P.C * ((twice P s).u/2)/(P.r/2) =
      (twice P s).C*(twice P s).u/(twice P s).r by
        unfold twice
        dsimp only
        ring]
    exact (twice P s).tiny
  ball := by
    rw [show 2*P.C * P.δ/(P.r/2) = 4*(P.C * P.δ/P.r) by ring]
    have h := s.ball
    have t : 0 ≤ P.C * P.δ / P.r := div_nonneg (mul_nonneg
      (zero_le_one.trans P.hc) (P.tp.le.trans P.td)) P.rp.le
    linarith

lemma half_slack : (half P s).t < (half P s).u := by
  change P.t < max (P.u/2) (P.δ/1048576) / 2
  linarith [s.step,P.tp,le_max_left (P.u/2) (P.δ/1048576)]

omit [LinearOrder ι] [Fintype ι] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma charge_eq (a : α) : (boost V).charge (half P s) a = V.charge (twice P s) a := by
  change ‖(2:ℂ) ^ V.p a * V.coeff a‖ * (P.r/2)^V.p a = ‖V.coeff a‖ * P.r^V.p a
  rw [norm_mul,norm_pow,Complex.norm_ofNat,mul_comm _ ‖V.coeff a‖,mul_assoc,← mul_pow]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

omit [Fintype ι] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem row_boost (r : Row V (twice P s)) : Row (boost V) (half P s) := by
  intro F i
  simp_rw [charge_eq]
  exact r F i

#print axioms half_slack
#print axioms charge_eq
#print axioms row_boost

end YMCS.Curvature.Jet
