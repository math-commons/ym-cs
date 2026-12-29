import CloverShellInteriorTrial
/-! Survival can be reused at any lower rate. The two original boxes serve for all radii. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
variable {Q : ℕ → (ℕ → Level) → Prop} {x : ℕ → ℝ} {m : ℕ+}
  {j i N : ℕ} {γ B C E K μ : ℝ}
variable {r u : ℝ}

open Forest.Coupling
variable {X Y : Laws M} {U : Shape} {W : Laws U} {δ η : ℝ}


lemma save_smaller (ha : η ≤ γ) (b : 0 ≤ B)
    (h : Comparison.Saved W Y (Forest.lost M γ B)) :
    Comparison.Saved W Y (Forest.lost M η B) := by
  have o : exp (-Forest.lost M γ B) ≤ exp (-Forest.lost M η B) := by
    refine exp_le_exp.mpr (neg_le_neg (sub_le_sub ?_ le_rfl))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) b
  exact ⟨h.1.trans o,h.2.trans o⟩

theorem Boxes.remap (z : Boxes p m B n) (hl : 2 ≤ l.val) (h : 58 ≤ m.val)
    (base : 0 ≤ B) (b : Centers z K)
    (o : Forest.FaceRound l τ p.r₀ p.r₀ k m.val n γ B)
    (pr : Forest.Prices p.c₀ D) (le : η ≤ γ)
    (bud : Forest.RoundBudget (Forest.count (doubled m)) p.C D K p.t₀ δ η B)
    (v : Forest.ForwardHistory l τ p.r₀ p.r₀ k n B W X Y) (w : Tall (2*m.val) M) :
    Forest.Faces W X δ (η*B) := by
  have i : Full m.val z.full.last := by rw [z.cube]; exact fun _ => rfl
  have j : Half m.val z.half.last := by
    rw [z.slab]
    intro a
    simp only [halved]
    split <;> rfl
  have data : ∀ j ∈ ({0,k} : Finset ℤ), FiniteWilson j (B*(l.val:ℝ)^n) (l.val^n*m.val) :=
    fun _ _ => Bridge.Chart.finite_wilson (by positivity) _ _
  have c : Forest.Witnesses z.full z.half (Forest.count (doubled m)) K :=
    ⟨z.ratio,(congrArg Forest.count z.cube).le,b.1,b.2,finite_strips z hl h base data⟩
  exact c.new_radius (save_smaller le base (o z.full.history z.full.size).1)
    (save_smaller le base (o z.half.history z.half.size).1)
    pr p.power.le p.cost bud (mirror_face δ hl h i j base data v w)

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
