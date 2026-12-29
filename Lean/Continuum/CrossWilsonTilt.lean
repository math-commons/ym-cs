import CrossPlaneTilt

/-!
# Separating the determinant from a real source

The cost of the signed weight is a single ratio of partition functions.
The source occurs only in an ordinary positive Wilson integral.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist
variable {N : Shape} {β : ℝ} {k : ℤ} {d : ℕ}
variable {e : (N 2).val = d+1} {F G : Field N → ℝ}

def wilsonBill (β : ℝ) (G : Field N → ℝ) :=
  ∫ U, Torus.gauge β U * G U ∂prior N

lemma bill_int (β : ℝ) (a : Continuous F) :
    Integrable (fun U => Torus.gauge β U * F U) (prior N) :=
  ((gauge_continuous β).mul a).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma bill_positive (β : ℝ) (a : Continuous F) (b : ∀ U, 0 < F U) :
    0 < wilsonBill β F := by
  obtain ⟨V,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (((gauge_continuous β).mul a).continuousOn)
  have d : 0 < Torus.gauge β V * F V := mul_pos (gauge_pos _ _) (b V)
  refine d.trans_le ?_
  have q := integral_mono (integrable_const (μ:=prior N) _) (bill_int β a)
    (fun U => h (Set.mem_univ U))
  simpa [wilsonBill] using q

lemma bill_square (β : ℝ) (a : Continuous F) (b : Continuous G) (c : ∀ U, 0 < G U) :
    wilsonBill β (fun U => F U * G U) ^ 2 ≤
      wilsonBill β (fun U => F U ^ 2) * wilsonBill β (fun U => G U ^ 2) := by
  let x := wilsonBill β (fun U => F U * G U)
  let y := wilsonBill β (fun U => G U ^ 2)
  let z := wilsonBill β (fun U => F U ^ 2)
  have p : 0 < y := bill_positive β (b.pow _) (fun U => pow_pos (c U) _)
  have t : 2*x*y*x ≤ y^2*z + x^2*y := by
    unfold x y z
    -- Keep the coefficients fixed while integrating the scalar square.
    change 2*x*y*(∫ U, Torus.gauge β U * (F U * G U) ∂prior N) ≤
      y^2*(∫ U, Torus.gauge β U * F U ^ 2 ∂prior N) +
      x^2*(∫ U, Torus.gauge β U * G U ^ 2 ∂prior N)
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((bill_int (F:=fun U => F U ^ 2) β (a.pow 2)).const_mul _) ((bill_int (F:=fun U => G U ^ 2) β (b.pow 2)).const_mul _)]
    apply integral_mono ((bill_int (F:=fun U => F U * G U) β (a.mul b)).const_mul _)
      (((bill_int (F:=fun U => F U ^ 2) β (a.pow 2)).const_mul _).add ((bill_int (F:=fun U => G U ^ 2) β (b.pow 2)).const_mul _))
    intro U
    simp only [Pi.add_apply]
    nlinarith only [mul_nonneg (gauge_pos β U).le (sq_nonneg (y * F U - x * G U))]
  change x^2 ≤ z*y
  apply le_of_mul_le_mul_right _ p
  linarith

def determinantBill (N : Shape) (β : ℝ) (k : ℤ) :=
  wilsonBill β (fun U : Field N => ‖determinant k U‖ ^ 2)

def partitionRatioSq (N : Shape) (β : ℝ) (k : ℤ) :=
  determinantBill N β k * Conditional.norm0 N β / ‖Torus.Z N β k‖^2

def wilsonTilt (β : ℝ) (F : Field N → ℝ) :=
  wilsonBill β (fun U => Real.exp (F U) ^ 2) / Conditional.norm0 N β

theorem signed_wilson (p : 0 ≤ β) (k : ℤ) (c : Continuous F) :
    readReal β k (fun U => Real.exp (F U)) ^ 2 ≤
      partitionRatioSq N β k * wilsonTilt β F := by
  let H := fun U => Torus.density β k U * (Real.exp (F U) : ℂ)
  have d : (∫ U, ‖H U‖ ∂prior N) =
      wilsonBill β (fun U => ‖determinant k U‖ * Real.exp (F U)) := by
    unfold wilsonBill
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [H,Torus.density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_pos _ _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc]
  have b := (norm_integral_le_integral_norm (μ:=prior N) H).trans_eq d
  have e := bill_square β (determinant_continuous k).norm c.rexp (fun _ => Real.exp_pos _)
  have q := Conditional.norm_pos N β
  have v := norm_pos_iff.mpr (partition_ne p k N)
  unfold readReal expectation
  calc
    _ ≤ ‖(∫ U, H U ∂prior N) / Torus.Z N β k‖^2 :=
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
    _ ≤ determinantBill N β k * wilsonBill β (fun U => Real.exp (F U) ^ 2) /
        ‖Torus.Z N β k‖^2 := by
      rw [norm_div,div_pow]
      exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) b 2).trans e)
        (by positivity)
    _ = _ := by unfold partitionRatioSq wilsonTilt; field_simp

theorem plane_wilson (p : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val) (c : Continuous F)
    (s : PlaneRead F) :
    Real.exp (2 * ((N 2).val:ℝ) * readReal β k F) ≤
      partitionRatioSq N β k * wilsonTilt β (planeSum F) := by
  have a := plane_tilt p k h c s
  rw [mul_assoc,two_mul,Real.exp_add,← sq]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le a 2).trans
    (signed_wilson p k (plane_sum_cont c))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
