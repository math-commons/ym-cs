import HaarTerminalGrid
/-!
# Automatic link bounds at the terminal chart under the thermal size conditions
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}
open Extract
namespace HaarCost
variable {x : Record} {D θ c b E κ u : ℝ} {R : Shape3} {γ : Grid D θ k l.val}

variable {ξ η : ℝ} {p₀ : PhaseConstants} {Q : Shape3 → Prop}

theorem links (f : Choice P a h s δ p w r d m) (rate : YMCS.Level.PureGuard.Tent.Rates P h ρ J t η ξ p₀)
    (prot : Tent.Protected γ t) (size : m ≤ γ.scheme.H)
    (ready : YMCS.Level.PureGuard.Ready γ h η p₀) (cap : 16 ≤ s*x.coupling)
    (e : AtMesh γ.scheme R 0 x) (inv : Slice.Admitted x.law.a)
    (last : Charts.Last P ht J ρ h k n x) :
    YMCS.Level.PureGuard.Links p₀ s x := by
  obtain ⟨C,A,G,path,part⟩ := last
  obtain ⟨N,room,paid⟩ := prot
  have wide : Tall (4*N) x.shape := by rw [e.1]; exact tall_site (B:=γ.scheme) room R 0
  have tall : Tall m x.shape := by rw [e.1]; exact tall_site (B:=γ.scheme) size R 0
  have cover := (f.cover _ tall).trans (tube_mono (half_le_self f.space.pos.le))
  have hy := rate.base.radius
  have z := rate.base.width.trans (half_le_self hy.le)
  have growth : Growth (actionAt P n x.coupling A G) s x.coupling x.law k p₀.C p₀.C :=
    Tent.LocalCorrection.growth (n:=N) (b:=p₀.C) (r:=ξ) (s:=s) part path inv f.space rate.base.nn hy z rate.width wide paid rate.budget cover
  have level := ready 0
  rw [← e.2] at level
  unfold YMCS.Level.PureGuard.Links
  refine Growth.link (u:=p₀.C) (b:=p₀.C) (q:=p₀.κ+2*p₀.c^2) (c:=η+(p₀.κ+2*p₀.c^2)) growth path inv f.space part.real rate.base.lower cover (f.inner.trans f.nested)
    cap hy z rate.base.deep rate.base.nn level.1 level.2.1 rate.base.price ?_
  rw [add_mul η]
  exact add_le_add_left level.2.2 _

def Estimate (D θ s ε : ℝ) (k : ℕ) (R : Shape3) (x : Record) :=
  0 < vacuumSize x ∧
  vacuumSize x * exp (-slackLog (price D θ (FiveBox.vol R) + ε) k) ≤ capMass s x ∧
  capMass s x ≤ vacuumSize x * exp (-slackLog (price D θ (FiveBox.vol R) - ε) k)

#print axioms links

end HaarCost

end YMCS.Level.PureGuard

