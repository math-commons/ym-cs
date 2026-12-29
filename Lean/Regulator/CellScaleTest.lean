import CellPhysical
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

variable {m : ℕ}

/-- At a grid with inverse coupling B give each face failure
probability exp(-δ)/B^4. -/
def allowance (A α δ B : ℝ) := (A+15*log B+δ)/(α*B)

def risk (M : Shape) (δ B : ℝ) := 3*count M*(exp (-δ)/B^4)

lemma allowable {α δ : ℝ} (a : 0 ≤ A) (p : 0 < α) (d : 0 ≤ δ) (b : 1 ≤ B) :
    0 ≤ allowance A α δ B ∧ exp A * B^11 * exp (-(α*allowance A α δ B*B)) =
      exp (-δ)/B^4 := by
  have e := zero_lt_one.trans_le b
  have h := log_nonneg b
  constructor
  · unfold allowance; positivity
  · rw [← factor_price e,allowance,
      show α*((A+15*log B+δ)/(α*B))*B = (A+15*log B+δ) by field_simp,
      show -(A+15*log B+δ-A-11*log B) = -δ - 4*log B by ring,
      Real.exp_sub,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log e]

lemma risk_step (p : 0 < B) (j : 2 ≤ l.val) (M : Shape) (δ : ℝ) :
    2*risk (fine l M) δ (l.val*B) ≤ risk M δ B := by
  have a : 2 ≤ (l.val:ℝ) := by exact_mod_cast j
  have w : 0 ≤ risk M δ B := by unfold risk; have := count_pos M; positivity
  have h : risk (fine l M) δ (l.val*B) = risk M δ B / l.val := by
    rw [risk,count_dilation,risk]
    field_simp
  rw [h,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [a,w])

def alert (r : ℝ) (f : Test M) : Test M where
  w U := max ((exterior M r).w U) (f.w U)
  meas := (exterior M r).meas.max f.meas
  lo U := (f.lo U).trans (le_max_right _ _)
  hi _ := max_le (Test.hi _ _) (f.hi _)
end
end YMCS.Torus.Vacuum.Forest
