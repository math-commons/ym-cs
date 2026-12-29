import CloverShellInteriorBall
/-! The accumulated size of the gauge displacements through any number of earlier scales is at most twice the last one. -/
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

lemma free_half (hl : 32 ≤ l.val) (h : (l.val:ℝ) ≤ B) :
    2*freeLimit l (radius (l.val*B)) (radius (l.val*B)) ≤
      freeLimit l (radius B) (radius B) := by
  have g : 32 ≤ (l.val:ℝ) := by exact_mod_cast hl
  have a : 1 < (l.val:ℝ) := by linarith only [g]
  have v := zero_lt_one.trans a
  have j := a.trans_le h
  have u := zero_lt_one.trans j
  have b := le_mul_of_one_le_left u.le a.le
  have r := scale_free l (j.trans_le b)
  rw [sqrt_mul v.le,log_mul v.ne' u.ne'] at r
  have f := log_le_log v h
  have m := mul_le_mul_of_nonneg_left f
    (by unfold spreadCost; positivity : 0 ≤ spreadCost l * √2)
  have o : 4 ≤ √(l.val:ℝ) := (le_sqrt (by norm_num) v.le).mpr (by linarith only [g])
  have p := free_pos l (j.trans_le b)
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr u)
  linarith only [scale_free l j,m,r,mul_le_mul_of_nonneg_right o
    (mul_nonneg (sqrt_nonneg B) p.le)]

end
end YMCS.Torus.Vacuum.Forest
