import LevelPureEstimates
/-!
# The exact cost from a local improvement on the current signed density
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

variable {c d γ : ℝ} {b : ℕ}

def Repairs (B : Schedule) (l : ℕ+) (k b : ℕ) (w q d γ a r : ℝ) :=
  ∀ R, faces R ≤ 648 → ∀ j,
    let M := site B R j
    let t := betaAt B j
    let β := betaAt B (j+1)
    ∀ I : Laws (fine l M),
      Patch.Descent (Noise.region (fine l M) ((4*a)^2/2) \ Noise.region (fine l M) r)
        I b w β k q d →
      loss l M a r t I ≤ exp (-(γ*β)) * I.mass

theorem repairs (b : ℕ) (a : ℝ) (h : 0 < w) (v : w ≤ 1) (y : 0 < γ) (z : 0 ≤ d)
    (f : π*θ ≤ 1) (u : π*θ ≤ SiteCut.Positive.allowance c)
    (e : d*(π*θ) + 4*γ ≤ q) (hr : 0 < r) (p : 8*l.val*γ ≤ r) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid D θ k l.val, Repairs g.scheme l k b w q d γ a r := by
  filter_upwards [Patch.all_peaks (A:=D) (m:=b) (l:=l) h v y z f u e,
    Patch.charge (A:=D) y hr p f u] with k peak noise
  intro g R x j
  dsimp only
  intro I desc
  have w' := peak g R x (j+1)
  dsimp only at w'
  rw [← fine_site (B:=g.scheme) (l:=l) rfl R j] at w'
  have paid := w' I _ ((borel _ _).diff (borel _ _)) desc
  have nn : 0 ≤ I.mass := integral_nonneg fun _ => norm_nonneg _
  exact (add_le_add paid le_rfl).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (noise g R x j) nn)

#print axioms repairs

end YMCS.Level.PureGuard
