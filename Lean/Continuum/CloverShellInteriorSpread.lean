import CloverShellInteriorChord
/-! Use the spread of the actual coarse links as a common reference on the tree. The relative distance is small on every free edge. -/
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

theorem on_spread (l : ℕ+) (V : Field M) : OnTree l M (spread l V) := by
  apply tree_iff.mpr
  intro e
  obtain ⟨_,y,rfl⟩ := e
  exact if_neg (show ¬crossing l M (incoming y) from inside y)

def spreadCost (l : ℕ+) := (8*(l.val:ℝ))^2 + 1 + 2*(14*(l.val:ℝ))^2

lemma free_exact (l : ℕ+) (r : ℝ) :
    freeLimit l r r = spreadCost l * √(2*r) := by
  unfold freeLimit treeLimit mismatchLimit legPrice spreadCost
  ring

lemma relative_limit (l : ℕ+) : Tendsto (fun B => freeLimit l (radius B) (radius B))
    atTop (𝓝 0) := by
  simp only [free_exact]
  simpa only [mul_zero,sqrt_zero] using (radius_zero.const_mul 2).sqrt.const_mul (spreadCost l)

lemma free_pos (l : ℕ+) (h : 1 < B) : 0 < freeLimit l (radius B) (radius B) := by
  have i := log_pos h
  have j := zero_lt_one.trans h
  rw [free_exact,radius]
  unfold spreadCost
  positivity

lemma scale_free (l : ℕ+) (h : 1 < B) :
    √B * freeLimit l (radius B) (radius B) = (spreadCost l * √2) * log B := by
  have j := zero_lt_one.trans h
  rw [free_exact,radius,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_div (sq_nonneg _),
    sqrt_sq (log_pos h).le]
  have u := sqrt_pos.mpr j
  field_simp

end
end YMCS.Torus.Vacuum.Forest
