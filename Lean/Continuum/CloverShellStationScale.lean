import CloverShellStationTruncate
/-! The logarithmic neighborhood stays away from winding. Exponential row weights absorb its local quadratic loss uniformly. -/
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
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}
open YMCS.Ward.Path (offset close changes unchanged)
variable {o x y : Site M} {i : Axis}
open YMCS.Ward.Path (actualGrid locate)
local notation "δ₁" => Prediction.d

def horizon (r B : ℝ) := 1 + log B / r

def viewPrice (r : ℝ) := (2+4/r)^2

lemma interior_price (x : ℝ) (a : 0 ≤ x) (b : 0 < r) :
    (2*(x+1))^2 ≤ viewPrice r * exp (r*x) := by
  have e : 2*(x+1) ≤ (2+4/r)*exp (r*x/2) := by
    have f := mul_le_mul_of_nonneg_left (add_one_le_exp (r*x/2)) (by positivity : 0 ≤ 2+4/r)
    refine le_trans ?_ f
    field_simp
    linarith only [mul_nonneg b.le (mul_nonneg b.le a)]
  refine (pow_le_pow_left₀ (by positivity) e 2).trans_eq ?_
  rw [mul_pow,viewPrice,sq (exp _),← exp_add,add_halves]

lemma horizon_close (x o : Site M) (h : separation x o + 1 ≤ horizon r B)
    (v : 2*horizon r B ≤ n) (w : Tall n M) (i : Axis) : close o x i := by
  have a : ((offset o x i).natAbs:ℝ) ≤ separation x o := (actualGrid M).axis o x i
  have u : 2*(((offset o x i).natAbs:ℝ)+1) ≤ (n:ℝ) := by linarith only [a,h,v]
  exact (show 2*((offset o x i).natAbs+1) ≤ n by exact_mod_cast u).trans (w i)

lemma distant_price (x : ℝ) (p : 0 < r) (h : 1 ≤ log B) (v : 1 < B)
    (e : ¬ x + 1 ≤ horizon r B) :
    1 ≤ √(2*radius B) * exp (r*x) := by
  have g : log B ≤ x*r := (div_le_iff₀ p).mp (by unfold horizon at e; linarith only [e])
  have j := zero_lt_one.trans v
  have b := exp_le_exp.mpr g
  rw [exp_log j,mul_comm x] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (sqrt_nonneg _))
  rw [← div_le_iff₀ j]
  apply (le_sqrt (by positivity) (mul_nonneg zero_le_two (radius_nn j))).mpr
  rw [radius]
  field_simp
  nlinarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀ h (n:=2)) j.le,v]

end
end YMCS.Torus.Vacuum.Forest
