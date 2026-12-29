import LevelPureTogether
/-!
# An explicit input radius for a growing number of prediction steps
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}
open SiteCut (Place)

def radius (l : ℕ+) (q : ℝ) (n : ℕ) := q / ((l.val:ℝ)^10)^n

theorem radius_le (hl : 32 ≤ l.val) (hq : 0 < q) (n : ℕ) :
    0 < radius l q n ∧ radius l q n ≤ q := by
  have z : 1 ≤ (l.val:ℝ) := by exact_mod_cast (show 1 ≤ l.val by omega)
  unfold radius
  exact ⟨by positivity,div_le_self hq.le (one_le_pow₀ (one_le_pow₀ z))⟩

theorem expansion (hl : 32 ≤ l.val) (hq : 0 < q) :
    (coarseLimit l (radius l q 1) (radius l q 1))^2/2 ≤ q := by
  let L := (l.val:ℝ)
  have h : 32 ≤ L := by unfold L; exact_mod_cast hl
  have a : 1 ≤ L^2 := one_le_pow₀ (by linarith)
  have v : 32^3 ≤ L^3 := pow_le_pow_left₀ (by norm_num) h _
  have b : 1584*L^2+4 ≤ L^5 := by
    rw [show L^5=L^3*L^2 by ring]
    linarith only [a,mul_le_mul_of_nonneg_right v (sq_nonneg L)]
  have dx := (radius_le hl hq 1).1
  have u : coarseLimit l (radius l q 1) (radius l q 1) =
      (1584*L^2+4)*√(2*radius l q 1) := by
    unfold coarseLimit mismatchLimit legPrice L
    ring
  rw [u,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (L^5)^2 * (2*radius l q 1)/2 := by gcongr
    _ = q := by
      have ne : L ≠ 0 := by linarith
      change (L^5)^2 * (2*(q / (L^10)^1))/2 = q
      field_simp

#print axioms radius_le
#print axioms expansion

end YMCS.Level.PureGuard
