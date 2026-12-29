import LevelPureSites
/-!
# The even absolute estimate bounds the actual starting error of the same history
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

theorem start_bound (hk : Ready g (x/2) σ) (hx : 0 < x) (b : faces R ≤ 648) (j : ℕ) :
    let N := site g.scheme R j
    let β := betaAt g.scheme j
    outside x (Laws.start N β k) ≤ exp (-(4*(σ*β))) * (Laws.start N β k).mass := by
  let N := site g.scheme R j
  let β := betaAt g.scheme j
  have v : small N (x/2) ⊆ Noise.region N x := by
    intro U h i e f
    exact (marked_defect (half_pos hx).le h i e f).trans (by linarith)
  have h := (hk.2.2.2.2 R b j _ (borel _ x) v).2.1
  have m : mass β k (Noise.region N x) ≤ (Laws.start N β k).mass := by
    rw [mass,← integral_indicator (borel N x)]
    exact integral_mono ((density_integrable β k).norm.indicator (borel N x))
      (density_integrable β k).norm (Set.indicator_le_self' (fun _ _ => norm_nonneg _))
  exact (clipped_loss k β (borel N x)).trans_le (h.trans
    (mul_le_mul_of_nonneg_left m (exp_pos _).le))

def rate (B : Schedule) (σ : ℝ) (j : ℕ) := exp (-(4*(σ*betaAt B j)))

theorem origin_bound (hk : Ready g (x/2) σ) (hx : 0 < x) (b : faces R ≤ 648) (j n : ℕ) :
    let J := origin l n (site g.scheme R j) (betaAt g.scheme j) k
    outside x J ≤ rate g.scheme σ (n+j) * J.mass := by
  dsimp only [origin,rate]
  rw [site_grid (B:=g.scheme) (l:=l) rfl,beta_grid (B:=g.scheme) (l:=l) rfl]
  exact start_bound hk hx b _

#print axioms start_bound
#print axioms origin_bound

end YMCS.Level.PureGuard
