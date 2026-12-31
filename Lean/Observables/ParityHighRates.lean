import ParityHighInitial
import ParityHighRemoval
import ParityStartLimit
/-!
# Refinement rate of the initial cutoff

There are at most three high coordinates per fine site.
The squared cutoff radius grows linearly with the separation in
output mesh units, at a fixed physical separation.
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

def volumeFactor (l m : ℕ+) := 3 * (8 * (m.val:ℝ) * l.val)^3

theorem owner_bound (p : geometry (τ:=τ) m j hL g s) :
    owners s ≤ volumeFactor l m * (meshRatio l j)^3 := by
  have count₁ (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by
    simp only [Site,Fintype.card_pi,ZMod.card]
  have h : Fintype.card (Free s.l s.M) ≤ Fintype.card (Slice.Edge s.l s.M) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change _ ≤ Fintype.card (Site (Cells.fine s.l s.M) × Axis) at h
  conv_rhs at h => rw [Fintype.card_prod,p.2.2.2.1,count₁]
  have y : Fintype.card (Free s.l s.M) ≤ (count m j)^3 * 3 := by
    simpa only [obs,grid,cube,Finset.prod_const,card_univ,Axis,Fintype.card_fin] using! h
  have u : owners s ≤ (count m j:ℝ)^3 * 3 := by unfold owners; exact_mod_cast y
  refine u.trans_eq ?_
  unfold volumeFactor meshRatio count
  push_cast
  field_simp

def cutRate (z : ℝ) := S.setup.ε ^ 2 / (8*z)
def cutFactor (l m : ℕ+) :=
  2 * (volumeFactor l m * tailConstant Colour.Triple + 1)

def escapeBound (z x : ℝ) := cutFactor l m * (x^3 * Real.exp (-(cutRate S z*x)))

theorem escape_bound {Z : Cluster.Sample} (a : started S Z x s)
    (d : x = z * s.output) (hz : 0 < z) (hx : 1 ≤ x)
    (vol : owners s ≤ volumeFactor l m * x^3) :
    escape s ≤ escapeBound S m z x := by
  have sc : s.output = x/z := by rw [d,mul_div_cancel_left₀ _ hz.ne']
  have h : -((s.p.ε/s.ε)^2)/8 = -(cutRate S z*x) := by
    have eq : (s.ε^2)⁻¹ = x/z := by
      rw [← sc]; exact (eq_inv_of_mul_eq_one_left s.scale).symm
    rw [a.2.2.2.1,div_pow,div_eq_mul_inv _ (s.ε^2),eq,cutRate]
    ring
  have c := tail_nonneg (E:=Colour.Triple)
  have a₀ := mul_nonneg (show 0 ≤ owners s by unfold owners; positivity) c
  have w : Real.sqrt (owners s * tailConstant Colour.Triple) ≤
      (volumeFactor l m * tailConstant Colour.Triple + 1) * x^3 := by
    have u := Real.sq_sqrt a₀
    have q := mul_le_mul_of_nonneg_right vol c
    have v := one_le_pow₀ hx (n:=3)
    nlinarith [sq_nonneg (Real.sqrt (owners s * tailConstant Colour.Triple)-1)]
  unfold escape radiusLoss escapeBound cutFactor
  rw [h,← mul_assoc, mul_assoc 2 (volumeFactor l m * tailConstant Colour.Triple + 1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (by norm_num)) (Real.exp_pos _).le

#print axioms owner_bound
#print axioms escape_bound
end YMCS.Torus.ParityClover.Grid
end
