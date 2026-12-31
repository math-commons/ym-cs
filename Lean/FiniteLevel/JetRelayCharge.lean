import JetRelaySize
/-!
# Paying both background remainders at every scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.Curvature.Scales
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
lemma degree (m n : ℕ) (hn : n ≤ m) :
    w.x^m / w.F^n = z^n * w.x^(m-n) := by
  have e := congrArg (w.x^·) (Nat.add_sub_of_le hn)
  rw [pow_add] at e
  rw [← e,show w.x^n = z^n*w.F^n by rw [x,mul_pow]]
  have := w.fp
  field_simp

lemma mean_pay (n : ℕ) (hn : n ≤ 2) :
    (w.old d).w 0 * (powerPrice p.ε (2*(1+n)) / w.F^(1+n)) ≤
      r.payMean n*z^n*(w.x^(3-n)*exp (-(r.c*w.x))) := by
  have f := w.fp
  have k := r.budget_pos
  have t := w.xp
  have g := powerPrice_pos p.room.scale (2*(1+n))
  have a : (w.old d).w 0 ≤ r.budget * (w.F*w.x^3) * exp (-(r.c*w.x)) :=
    (w.bond_price d).trans (mul_le_mul_of_nonneg_left w.decay_double (by
      change 0 ≤ r.budget * (w.F*w.x^3)
      positivity))
  refine (mul_le_mul_of_nonneg_right a (by positivity :
    0 ≤ powerPrice p.ε (2*(1+n)) / w.F^(1+n))).trans_eq ?_
  rw [Rule.payMean,mul_assoc _ (z^n),← mul_assoc (z^n),← w.degree 3 n (by omega),
    pow_add,pow_one]
  field_simp

lemma pair_pay (n : ℕ) (hn : n ≤ 2) :
    (w.step d).weight * exp (-(w.step d).separation) *
      (powerPrice p.ε (2*(2+n)) / w.F^(2+n)) ≤
      r.payPair n*z^n*(w.x^(6-n)*exp (-(r.c*w.x))) := by
  have f := w.fp
  have k := r.K_pos
  have t := w.xp
  have g := powerPrice_pos p.room.scale (2*(2+n))
  have i := (w.decay_pair d).trans w.decay_double
  have a (j) : (w.step d).w j ≤ r.K * (w.F*w.x^3) := w.leaf_price d j
  have h := (w.step d).wp 1
  unfold PairStep.weight
  calc
    _ ≤ (r.K * (w.F*w.x^3)) * (r.K * (w.F*w.x^3)) * exp (-(r.c*w.x)) *
        (powerPrice p.ε (2*(2+n)) / w.F^(2+n)) := by gcongr <;> apply a
    _ = _ := by
      rw [Rule.payPair,mul_assoc _ (z^n),← mul_assoc (z^n),← w.degree 6 n (by omega),pow_add]
      field_simp

#print axioms mean_pay
#print axioms pair_pay
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
