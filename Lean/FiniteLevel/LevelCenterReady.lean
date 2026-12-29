import LevelCenterMargin
import LevelTiltProof
import LevelTrim
/-!
# Absolute terminal comparison before a normalization hypothesis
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
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}

structure BeforePrice (g : Grid D θ K₀ l.val) (R : Shape3) (s h σ : ℝ)
    (d n : ℕ) (X : ℕ → Record) : Prop where
  endGrid : AtMesh g.scheme R 0 (X n)
  comparison : ‖genuine g.scheme K₀ n R - capTrace s (X n)‖ ≤
    capMass s (X n) / exp (4*speed g σ)
  close : PriceAt s σ (X n) → Checked g R s h σ d n X

theorem Recorded.before_price (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates g s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded K₀ g.scheme s σ d) (sz : faces R ≤ 648)
    {Y : Laws (site g.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R 0) (betaAt g.scheme 0) K₀ Y X)
    (rep : LocalRepairs P ht J ρ h u₀ r b₀ K₀ q n X)
    (ph : LocalLogs p₀ K₀ P a h s δ p w r d n X) : BeforePrice g R s h σ d n X := by
  have last : AtMesh g.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  refine ⟨last,?_,f.local_checked c bill hJ hy room fund cost sz rep ph⟩
  have e := f.interior c fund sz (f.remove c bill rep hJ hy room)
    (f.phases (g:=g) cost (c.choice.inner.trans c.choice.nested) sz ph)
  have u := (Contour.Route.chain e.1).absolute
  rw [mul_assoc,reset,last.2] at u
  have src := f.original (S:=g.scheme) rfl σ
  rw [Nat.add_zero] at src
  rw [src]
  exact u

lemma cap_bound (s : ℝ) (x : Record) : ‖capTrace s x‖ ≤ capMass s x :=
  norm_integral_le_integral_norm _

#print axioms Recorded.before_price
#print axioms cap_bound

end YMCS.Level.PureGuard
