import HaarPhase
/-!
# Paying all terminal signs from one weighted inequality by reflection positivity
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
variable {Q : Shape3 → Prop} {F G : Logs} {σ S z : ℝ} {Y : Shape3 → ℕ → Record}

def Weighted (Q : Shape3 → Prop) (F : Logs) (z S : ℝ) :=
  F big ≤ z + S ∧
  (Q = FiveBox.Boxes → deficit F + 8*(F big-z) ≤ S) ∧
  (Q = Eight → coverCost F + 40*(F big-z) ≤ S)

theorem five_budget (shape : FiveBox.Boxes R)
    (upper : ∀ U, FiveBox.Boxes U → G U ≤ F U + 1)
    (center : z ≤ G big + 1) (weight : Weighted FiveBox.Boxes F z S)
    (convex : 0 ≤ deficit G) : F R ≤ G R + (S + 15) := by
  have p := weight.1
  have bound := weight.2.1 rfl
  have u₀ := upper little (by simp [FiveBox.Boxes])
  have u₂ := upper triple (by simp [FiveBox.Boxes,Targets])
  have u₃ := upper sheet (by simp [FiveBox.Boxes,Targets])
  have u₄ := upper cube (by simp [FiveBox.Boxes,Targets])
  unfold deficit at bound convex
  rcases shape with rfl|rfl|rfl|rfl|rfl <;> linarith

theorem eight_budget (shape : Eight R)
    (upper : ∀ U, Eight U → G U ≤ F U + 1)
    (center : z ≤ G big + 1) (weight : Weighted Eight F z S)
    (convex : 0 ≤ coverCost G) : F R ≤ G R + (S + 79) := by
  have p := weight.1
  have bound := weight.2.2 rfl
  have u₀ := upper little (by simp [Eight])
  have u₂ := upper (2,1,1) (by simp [Eight])
  have u₃ := upper (4,1,1) (by simp [Eight])
  have u₄ := upper (2,3,1) (by simp [Eight])
  have u₅ := upper (4,3,1) (by simp [Eight])
  have u₆ := upper (2,3,3) (by simp [Eight])
  have u₇ := upper (4,3,3) (by simp [Eight])
  unfold coverCost at bound convex
  rcases shape with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith

theorem each (v : Standard Q) (q : Q R) (B : Schedule)
    (upper : ∀ U, Q U → B.logs k n U ≤ F U + 1)
    (center : z ≤ B.logs k n big + 1) (weight : Weighted Q F z S) :
    F R ≤ B.logs k n R + (S + 79) := by
  rcases v with rfl|rfl
  · exact (five_budget q upper center weight (B.deficit_nonneg k n)).trans
      (by linarith)
  exact eight_budget q upper center weight (cover_nonneg B k n)

#print axioms five_budget
#print axioms eight_budget
#print axioms each

end HaarCost

end YMCS.Level.PureGuard
