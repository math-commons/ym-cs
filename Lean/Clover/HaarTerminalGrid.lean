import HaarSandwich
/-!
# One lower bound for every recorded terminal mass in the standard families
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

variable {Q : Shape3 → Prop}

theorem eligible (hh : 0 < h) (hs : 0 < s) (band : π*θ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid D θ k l.val,
      let β := betaAt g.scheme 0
      1 ≤ β ∧ 16 ≤ s * β ∧ (k:ℝ) ≤ β ∧ BallReady β h := by
  obtain ⟨b,q⟩ := eventually_atTop.1 (eventual_ball hh)
  filter_upwards [tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually
    (eventually_ge_atTop (max b (16/s)))] with k y
  intro g
  have high : (k:ℝ) ≤ betaAt g.scheme 0 := by
    have z := (fraction g 0).trans
      (mul_le_of_le_one_left (positive _ _).le band)
    simpa only [pow_zero,mul_one] using z
  have ok : max b (16/s) ≤ betaAt g.scheme 0 := y.trans high
  exact ⟨le_trans (by exact_mod_cast (show 1 ≤ k from le_trans (by decide) g.level)) high,
    (div_le_iff₀' hs).mp ((le_max_right _ _).trans ok),high,q _ ((le_max_left _ _).trans ok)⟩

theorem last_grid (room : Interior P a h) (hs : 0 < s)
    (hy : 0 < ρ) (sub : h ≤ ρ) (deep : h ≤ P.y/2) (hJ : 0 ≤ J)
    (hd : 0 < D) (py : 0 < θ) (band : π*θ ≤ 1) (he : 0 < ε)
    (v : Standard Q) (q : Q R) (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (x : Record) (n : ℕ),
      AtMesh g.scheme R 0 x → Slice.Admitted x.law.a → Charts.Last P ht J ρ h k n x →
      0 < vacuumSize x ∧
      vacuumSize x * exp (-slackLog (price D θ (FiveBox.vol R) + ε) k) ≤ capMass s x := by
  obtain ⟨b,pb⟩ := Forest.prices (one_pos : (0:ℝ)<1)
  filter_upwards [eligible (l:=l) (D:=D) room.pos hs band,
    asymptotic hd py (FiveBox.vol R) (ballPrice P ρ J) b he] with k e y
  intro g x n m inv last
  have ok : 1 ≤ x.coupling ∧ 16 ≤ s * x.coupling ∧ (k:ℝ) ≤ x.coupling ∧
      BallReady x.coupling h := by rw [m.2]; exact e g
  obtain ⟨hb,cap,level,ready⟩ := ok
  obtain ⟨pos,lower⟩ := last_floor room hs hy sub deep hJ hb cap ready level last
    inv (width g m) pb
  rw [floor_eq g v q m] at lower
  exact ⟨pos,(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr y.1) pos.le).trans lower⟩

#print axioms eligible
#print axioms last_grid

end HaarCost

end YMCS.Level.PureGuard
