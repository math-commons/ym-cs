import LevelPureRoot
/-!
# Fixed even level with a radius allowed to decrease at high inverse coupling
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
open SiteCut

theorem root_start (e : Even k) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, ∀ M : Shape, EvenBox M → (Fintype.card (Place M):ℝ) ≤ 648*β^3 →
      ∀ x, 0 < x → √β*r ≤ β*x →
      outside x (Laws.start M β k) ≤ saving β r * (Laws.start M β k).mass := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ) < 1)
  obtain ⟨q,rfl⟩ := e
  rw [← two_mul]
  filter_upwards [eventually_ge_atTop 1,root_space (by norm_num : (0:ℝ)<1296) hr,
    root_log (overhead q + Mirror.constant q D) (9/2) (show 0 < r/8 by positivity)]
    with β b z h
  intro N u a x hx f
  have v : small N (x/2) ⊆ Noise.region N x := by
    intro U y i e t
    exact (marked_defect (half_pos hx).le y i e t).trans (by linarith)
  have o : overhead q + Mirror.bill q D β ≤ β*(x/2)/4 := by
    unfold Mirror.bill
    linarith only [h,f]
  have c : 2*(Fintype.card (Place N):ℝ) ≤ exp (β*(x/2)/4) :=
    (show _ ≤ 1296*β^3 by linarith only [a]).trans
      (z.trans (Real.exp_le_exp.mpr (by linarith only [f])))
  have t := (retained u p (half_pos hx) b o c (borel N x) v
    (show 0 ≤ √β*r/8 by positivity) (by linarith only [f])).2.1
  have m : mass β (↑(2*q:ℕ)) (Noise.region N x) ≤ (Laws.start N β (↑(2*q:ℕ))).mass := by
    rw [mass,← integral_indicator (borel N x)]
    exact integral_mono ((density_integrable β _).norm.indicator (borel N x))
      (density_integrable β _).norm (Set.indicator_le_self' (fun _ _ => norm_nonneg _))
  exact (clipped_loss _ β (borel N x)).trans_le (t.trans
    (mul_le_mul_of_nonneg_left m (exp_pos _).le))

#print axioms root_start

end YMCS.Level.PureGuard
