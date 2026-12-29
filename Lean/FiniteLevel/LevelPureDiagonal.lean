import LevelPureVanish
/-!
# A fixed even level with a growing ultraviolet prefix and a moving observation stop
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

variable {P : Plan l 1}

def MovingStop (P : Plan l 1) (a δ p w s r : ℝ) (B : Schedule) (k : ℕ) :=
  Tendsto (fun j => saving (betaAt B j) (r/2)) atTop (𝓝 0) ∧
    ∀ᶠ j : ℕ in atTop, ∀ R, faces R ≤ 648 → ∀ n, 20*n ≤ j →
      let M := site B R j
      let β := betaAt B j
      let X := exactLaw l B R k j n
      let T := (origin l n M β k).mass
      ∃ C A G I b d, History P a δ p w s r k n M β C A G I b d ∧
        X.trace = genuine B k (n+j) R ∧
        ‖asDensity X - asDensity I‖ + outside r I ≤ saving β (r/2) * T

theorem Band.diagonal (f : Band P a δ p w m s r)
    (g : Grid D θ k l.val) (v : π*θ ≤ 1) (hl : 32 ≤ l.val)
    (even : Even k) (h₀ : max 4 m ≤ g.scheme.H) :
    MovingStop P a δ p w s r g.scheme k := by
  obtain ⟨u,z⟩ := max_le_iff.mp h₀
  refine ⟨saving_zero g f.inner,?_⟩
  filter_upwards [uniform_inputs g v hl even u f.inner,absorb_count g v f.inner] with j h e
  intro R y n hn
  obtain ⟨C,A,G,I,b,d,hist⟩ := f.run k n (positive g.scheme j) (tall_site z R j)
  refine ⟨C,A,G,I,b,d,hist,Level.shared rfl R j n k,?_⟩
  obtain ⟨quiet,initial⟩ := h R y n hn
  have estimate := explicit hl n f.inner le_rfl hist quiet
  have nn : 0 ≤ (origin l n (site g.scheme R j) (betaAt g.scheme j) k).mass :=
    integral_nonneg fun _ => norm_nonneg _
  exact estimate.trans ((add_le_add initial le_rfl).trans (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (e n (by omega)) nn)))

#print axioms Band.diagonal

end YMCS.Level.PureGuard
