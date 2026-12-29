import LevelTiltCommon
/-!
# The physical log and one-competitor conditions imply the signed comparison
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
variable {I : Laws (fine l M)} {ht : 0 < t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}
variable {σ E : ℝ} {j m : ℕ} {g : Grid D θ k l.val} {S : Shape3}
variable {X : ℕ → Record} {P : Plan l 1} {i b₀ : ℕ} {J ρ u₀ z : ℝ}

theorem Recorded.local_variation (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates g s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k g.scheme s σ d) (sz : faces S ≤ 648)
    {Y : Laws (site g.scheme S j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme S j) (betaAt g.scheme j) k Y X)
    (rep : LocalRepairs P ht J ρ h u₀ r b₀ k q n X)
    (ph : LocalLogs p₀ k P a h s δ p w r d n X) :
    ‖asDensity (exactLaw l g.scheme S k j n) - asDensity (capLaw s Y)‖ ≤
      (capLaw s Y).mass / exp (4*(σ*betaAt g.scheme j)) :=
  f.sparse_variation c bill hJ hy room fund sz rep
    (f.phases (g:=g) cost (c.choice.inner.trans c.choice.nested) sz ph)

theorem Recorded.local_checked (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates g s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k g.scheme s σ d) (sz : faces S ≤ 648)
    {Y : Laws (site g.scheme S 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme S 0) (betaAt g.scheme 0) k Y X)
    (rep : LocalRepairs P ht J ρ h u₀ r b₀ k q n X)
    (ph : LocalLogs p₀ k P a h s δ p w r d n X)
    (price : PriceAt s σ (X n)) : Checked g S s h σ d n X :=
  f.sparse_checked c bill hJ hy room fund sz rep
    (f.phases (g:=g) cost (c.choice.inner.trans c.choice.nested) sz ph) price

#print axioms Recorded.local_variation
#print axioms Recorded.local_checked

end YMCS.Level.PureGuard
