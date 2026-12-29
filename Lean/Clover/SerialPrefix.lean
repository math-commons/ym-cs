import SerialMesh
import LevelChosenRun
/-!
# Every fixed initial segment satisfies the full physical chart requirement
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

namespace Serial
variable {α : ℝ} {g : 0 < α} {B : Book} {x : Record}

variable {j : ℕ}

def Through (P : Plan l 1) (a h s δ p w r : ℝ) (d j : ℕ) (X : ℕ → Record)
    (ht : 0 < t) (J ρ : ℝ) (k : ℕ) :=
  ∀ i, i ≤ j → Priced P ht J ρ h k i (X i) ∧ ChartsAt P a h s δ p w r d i X ht J ρ k

theorem collect (e : Recorded P a h s δ p w r d n M β k I X)
    (log : Tracked P a h s δ p w r d j X) (stop : j ≤ n) (hb : 0 < β)
    (rows : ∀ i, i ≤ j → Priced P ht J ρ h k i (X i)) :
    Through P a h s δ p w r d j X ht J ρ k := by
  intro i hi
  refine ⟨rows i hi,?_,?_⟩
  · intro u hu
    obtain ⟨b,z⟩ := log u (hu.trans_le hi)
    exact ⟨b,z,fun _ => Priced.at_link (rows u (hu.le.trans hi)) z⟩
  have pos : 0 < (X i).coupling := by rw [at_coupling e (hi.trans stop)]; positivity
  obtain ⟨C,A,G,v⟩ := P.runs i (X i).shape (X i).coupling pos
  exact ⟨C,A,G,v,(rows i hi v).1⟩

def Prefix (P : Plan l 1) (j : ℕ) (U : Bounds) :=
  ∀ {a h s δ p w r t J ρ : ℝ} {d : ℕ} (ht : 0 < t), 0 < h → 0 < d →
    0 < δ → h ≤ ρ → Within U t J ρ δ →
    ∀ {k : ℕ}, 1 ≤ k → ∀ {β₀ : ℝ}, 0 < β₀ →
    ∀ᶠ n : ℕ in atTop, j ≤ n ∧ ∀ {M : Shape} {β : ℝ} {I : Laws M} {X : ℕ → Record},
      β₀ ≤ β → Recorded P a h s δ p w r d n M β k I X →
      Tracked P a h s δ p w r d j X → Through P a h s δ p w r d j X ht J ρ k

theorem initial_segment (hl : 2 ≤ l.val) (P : Plan l 1) (j : ℕ) :
    ∃ U, Prefix P j U := by
  obtain ⟨α,t,g,h,a,sol⟩ := setup l (one_pos : (0:ℝ) < 1)
  obtain ⟨U,B,paid⟩ := stage hl (g := g) ⟨t,h,a,sol⟩ P j
  refine ⟨U,?_⟩
  intro a h s δ p w r t J ρ d ht ph dd hd sub bounds k hk β₀ floor
  obtain ⟨ε,he,work⟩ := paid k hk
  filter_upwards [early hl j floor he hd] with n en
  refine ⟨en.1,?_⟩
  intro M β I X large rec₀ log
  have hb := floor.trans_le large
  exact collect rec₀ log en.1 hb (work ht ph dd sub bounds (begins rec₀ hb) log
    (en.2 large rec₀)).2

#print axioms collect
#print axioms initial_segment

end Serial

end YMCS.Level.PureGuard
