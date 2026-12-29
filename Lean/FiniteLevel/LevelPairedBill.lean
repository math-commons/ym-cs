import LevelPairedRates
/-!
# The actual sum of annular and mismatch costs is exponentially small at all depths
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {V c B : ℝ} {j : ℕ}

theorem History.bill (hl : 2 ≤ l.val) (plan : PairRate l k m r V B c) (rs : r ≤ s)
    (h : History P a δ p w s r (↑(2*k:ℕ)) n M β C A₀ G I b d)
    (z : MeshBound m V B M β) :
    b + d ≤ decay c β * (origin l n M β (↑(2*k:ℕ))).mass := by
  induction h with
  | bare N hb route =>
    rw [add_zero]
    have u := plan.tail z 0 _ (start_major k N _)
    exact (outside_mono rs _).trans (u.trans (mul_le_mul_of_nonneg_right
      (decay_weaker (by linarith only [plan.pos]) hb.le)
      (integral_nonneg fun _ => norm_nonneg _)))
  | @step N β C A n G F I b d old branch route E W core fiber fit guard hb ih =>
    have fine₀ := z.finer hb
    let T := (origin l n (fine l N) β (↑(2*k:ℕ))).mass
    have nn : 0 ≤ T := integral_nonneg fun _ => norm_nonneg _
    have fine_price := mul_le_mul_of_nonneg_right (decay_fine hl plan.pos hb) nn
    have x := (ih fine₀).trans fine_price
    have y := (annulus_le a r I).trans (plan.tail fine₀ n _ old.major)
    have y₁ := y.trans ((mul_le_mul_of_nonneg_right
      (decay_weaker (by linarith only [plan.pos]) old.endpoints.2.2.le) nn).trans fine_price)
    have y₂ := mul_le_mul (plan.noise z) old.source.1
      (show 0 ≤ I.mass from integral_nonneg fun _ => norm_nonneg _) (exp_pos _).le
    rw [origin_step l N n β (↑(2*k:ℕ)) Laws.mass,loss,← add_assoc,← add_assoc]
    refine (add_le_add (add_le_add x y₁) y₂).trans ?_
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (sum_three (plan.sum _ z.floor)) nn

#print axioms History.bill

end YMCS.Level.PureGuard
