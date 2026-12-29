import LevelPureCalm
/-!
# Absolute estimates for the genuine signed history and exterior on a common schedule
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

variable {P : Plan l 1} {H : ℕ}

def Estimates (P : Plan l 1) (a δ p w s r σ : ℝ) (B : Schedule) (k H : ℕ) :=
  ∀ R, faces R ≤ 648 → ∀ j n,
    let M := site B R j
    let β := betaAt B j
    let X := exactLaw l B R k j n
    let T := (origin l n M β k).mass
    ∃ C A G I b d, History P a δ p w s r k n M β C A G I b d ∧
      I.good ∧ X.trace = genuine B k (n+j) R ∧
      b ≤ rate B σ (n+j) * T ∧
      ‖asDensity X - asDensity (capLaw s I)‖ ≤ b + d ∧
      (n ≤ H → ‖asDensity X - asDensity I‖ + outside r I ≤
        (n+1:ℝ) * rate B σ j * T)

theorem Band.estimates (f : Band P a δ p w m s r)
    (hk : Ready g (x/2) σ) (hx : 0 < x) (xr : x ≤ r)
    (hs : 0 < σ) (noise : Calm g.scheme x σ)
    (h : m ≤ g.scheme.H) (v : ∀ n ≤ H, Works l r r x n) :
    Estimates P a δ p w s r σ g.scheme k H := by
  intro R z j n
  have e : g.scheme.ell = l.val := rfl
  obtain ⟨C,A,G,I,b,d,hist⟩ := f.run k n (positive g.scheme j) (tall_site h R j)
  have start := origin_bound hk hx z j n
  have initial_bound := (outside_mono (xr.trans f.nested.le) _).trans start
  refine ⟨C,A,G,I,b,d,hist,hist.endpoints.2.1,Level.shared e R j n k,
    hist.source.2.trans_le initial_bound,hist.compare,?_⟩
  intro hn
  have calm' := quiet_grid (j:=j) (R:=R) e
    (fun i t => (noise R z i).trans (rate_mono e hs t)) n
  have z₀ := v n hn hist calm'
  have y : rate g.scheme σ (n+j) ≤ rate g.scheme σ j := rate_mono e hs (by omega)
  have b₀ := start.trans (mul_le_mul_of_nonneg_right y
    (show 0 ≤ (origin l n (site g.scheme R j) (betaAt g.scheme j) k).mass from
      integral_nonneg fun _ => norm_nonneg _))
  exact z₀.trans ((add_le_add b₀ le_rfl).trans_eq (by ring))

#print axioms Band.estimates

end YMCS.Level.PureGuard
