import LevelTiltHeight
/-!
# The square phase factor cancels cubic growth at every refinement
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}
variable {θ σ E : ℝ} {j m : ℕ} {g : Grid D θ k l.val} {S : Shape3}

theorem site_volume (B : Schedule) (S : Shape3) (j : ℕ) (sz : faces S ≤ 648) :
    Forest.count (site B S j) ≤ 216*(B.H:ℝ)^3*((B.ell:ℝ)^j)^3 := by
  have u := face_count B S j
  simp only [SiteCut.Place,Fintype.card_prod,Axis,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat] at u
  have v := u.trans_le (mul_le_mul_of_nonneg_right sz
    (show 0 ≤ (B.count j:ℝ)^3 by positivity))
  rw [Schedule.count,Nat.cast_mul,Nat.cast_pow,mul_pow] at v
  unfold Forest.count
  linarith only [v]

theorem square_price {x y : ℝ} (h : 0 < t) (b₀ : (k:ℝ)*y ≤ t)
    (hy : 0 ≤ y) (he : 0 ≤ E) (high : K * x ≤ E*k) :
    K * ((k:ℝ)/t)^2 * (x * y^3) ≤ E*t := by
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (K*x) * (k:ℝ)^2 * y^3 := by ring
    _ ≤ E*k * (k:ℝ)^2 * y^3 := by gcongr
    _ = E*((k:ℝ)*y)^3 := by ring
    _ ≤ E*t^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b₀ _) he
    _ = _ := by ring

#print axioms site_volume
#print axioms square_price

end YMCS.Level.PureGuard
