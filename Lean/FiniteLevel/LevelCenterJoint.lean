import LevelCenterInput
/-!
# One terminal lower estimate, capped count and shape deficit suffice for the plane test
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
variable {Y : Shape3 → ℕ → Record}
variable {E : ℝ}

def CenterTest (g : Grid D θ K₀ l.val) (P : Plan l 1) (a h s δ p w r u₀ : ℝ)
    (d b₀ : ℕ) (ht : 0 < t) (J ρ q : ℝ) (p₀ : PhaseConstants) (E : ℝ) (n : ℕ) :=
  ∃ Q Y L b, CenterInput g Q P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n Y L b ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*K₀:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*K₀)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*K₀))

theorem CenterTest.test (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates g s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded K₀ g.scheme s σ d) (budget : CenterBudget g σ E p₀)
    (test : CenterTest g P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n) :
    ShapeTest g s h σ d n := by
  obtain ⟨_,_,_,_,data,ceiling,five,eight⟩ := test
  exact (data.price c bill hJ hy room fund cost budget).shapes_test ceiling five eight

open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible

theorem Joined.center (u : Joined g s h σ d)
    (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates g s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded K₀ g.scheme s σ d) (budget : CenterBudget g σ E p₀) :
    ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (K₀:ℤ) V ∧
      ∃ e : Trial l K₀, Shared e V ∧
        ((∃ᶠ n in atTop, CenterTest g P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n) →
          Constructed K₀ ∧ (e.sees → GapAt K₀ (2*K₀))) := by
  obtain ⟨V,hV,obs,e,share,_,gap⟩ := u
  exact ⟨V,hV,obs,e,share,fun y₀ => gap (y₀.mono fun _ z₀ =>
    z₀.test c bill hJ hy room fund cost budget)⟩

#print axioms CenterTest.test
#print axioms Joined.center

end YMCS.Level.PureGuard
