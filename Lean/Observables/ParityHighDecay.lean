import ParityHighRates
/-!
# Uniform cutoff error along the actual first mesh

The displayed power 29 is a coarse majorant. Its exponential
coefficient is strictly positive at every fixed physical separation.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales Bare
open YMCS.Conditioned
variable (S : LadderScheme l τ 1) (m : ℕ+) (j : ℕ) (hL : 0 < L)
variable {s : PairStep 1} {z x : ℝ}

def cutConstant (z : ℝ) :=
  24 * cutFactor l m *
    (volumeFactor l m * (Bare.initialConstant S.setup / z)^2 * (volumeFactor l m + 2)^2) *
    (volumeFactor l m * Conditioned.base Colour.Triple)^3

def cutBound (z x : ℝ) :=
  cutConstant S m z * (x^29 * Real.exp (-(cutRate S z*x)))

theorem cut_bound {Z : Cluster.Sample} (a : started S Z x s)
    (d : x = z * s.output) (hz : 0 < z) (hx : 1 ≤ x)
    (vol : owners s ≤ volumeFactor l m * x^3) :
    cutCost s ≤ cutBound S m z x := by
  have h := escape_bound S m a d hz hx vol
  have w := a.2.2.2.2.2.1
  have sc : s.output = x/z := by rw [d,mul_div_cancel_left₀ _ hz.ne']
  have weight : s.weight = (Bare.initialConstant S.setup / z)^2 * x^8 := by
    rw [PairStep.weight,w 0,w 1,sc]
    ring
  have u : owners s + 2 ≤ (volumeFactor l m+2)*x^3 := by
    linarith [one_le_pow₀ hx (n:=3)]
  have b : 0 ≤ Conditioned.base Colour.Triple := by
    unfold Conditioned.base
    linarith [onePower_pos (E:=Colour.Triple) 2,onePower_pos (E:=Colour.Triple) 4,
      onePower_pos (E:=Colour.Triple) 6]
  have o : 0 ≤ owners s := by unfold owners; positivity
  have e : 0 ≤ escape s := radius_pos ..
  have t : 0 ≤ escapeBound S m z x := e.trans h
  have p : 0 ≤ volumeFactor l m := by unfold volumeFactor; positivity
  have y : 0 < x := lt_of_lt_of_le one_pos hx
  rw [cutCost,weight]
  refine le_trans (b:=24 * escapeBound S m z x *
    ((volumeFactor l m*x^3) * ((Bare.initialConstant S.setup / z)^2 * x^8) *
      ((volumeFactor l m + 2)*x^3)^2) *
    ((volumeFactor l m*x^3) * Conditioned.base Colour.Triple)^3) ?_ ?_
  · gcongr
  apply le_of_eq
  unfold escapeBound cutBound cutConstant
  ring

theorem bound_limits (hz : 0 < z) :
    Tendsto (fun j => escapeBound S m z (meshRatio l j)) atTop (𝓝 0) ∧
    Tendsto (fun j => cutBound S m z (meshRatio l j)) atTop (𝓝 0) := by
  have p := S.setup.room.scale
  have h : 0 < cutRate S z := by unfold cutRate; positivity
  constructor
  · simpa only [escapeBound,Function.comp_def,mul_zero] using
      ((polynomial 3 h).comp (ratio_limit l)).const_mul (cutFactor l m)
  simpa only [cutBound,Function.comp_def,mul_zero] using
    ((polynomial 29 h).comp (ratio_limit l)).const_mul (cutConstant S m z)

#print axioms cut_bound
#print axioms bound_limits
end YMCS.Torus.ParityClover.Grid
end
