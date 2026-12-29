import LoopMarkedWay
/-!
# An exact initial view when the zero-depth grid is propositionally identified
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open YMCS.Ward.Curvature
open ScoreRows.Propagation
variable {p : Setup l τ k} {q H : ℝ} {P : Shape} {d : ℕ}
    {T : Field M → Field N} {a : Site N → Site M}
    {F : Field P → Field M} {u : Site M → Site P}

lemma exact_initial (z : SingleChart p.t) (e : M = N)
    (r : HEq (id : Field M → Field M) T) :
    ∃ (b : Site M → Site N) (D : AngleSlot N → Series (AngleSlot M))
      (V : Field M → AngleSlot N → ℝ),
      EndsAt l 0 b ∧ ChainBound p 0 b D ∧
      (∀ U, InPatch p U → ‖V U‖ ≤ p.c ∧ LocalLift.view p V U = T U) ∧
      ∀ a x i, FieldSeries p.t p.c (angleEntry V a x i) (D ((x,i),a)) := by
  subst N
  have r₁ := eq_of_heq r
  subst T
  refine ⟨id,_,selectAngles p,fun x i => by simp,identity_bound p _,?_,?_⟩
  · rintro _ ⟨u,h,rfl⟩
    rw [LocalLift.view,select_on z u h]
    exact ⟨h,rfl⟩
  intro a x i u h w
  rw [angleEntry,select_on z u h,identityRows,letter_eval,mul_one]

lemma zero_grid (l : ℕ+) (M : Shape) : M = subGrid l M 0 := by
  funext j
  apply Subtype.ext
  simp [subGrid,fine,dilation]

def Direct (p : Setup l τ k) (q H : ℝ) (d : ℕ)
    (T : Field M → Field (subGrid l M d)) :=
  ∃ (B : LocalLift.Moves l M) (V : Views l M), Steps p V B q d ∧ SequenceRows p B d H ∧
    ∀ U, InPatch p U → LocalLift.view p (V d) U = T U

lemma direct_zero (z : SingleChart p.t) (c : 0 ≤ q) (a : LocalLift.fee p q < 1)
    {T : Field M → Field (subGrid l M 0)} (r : HEq (id : Field M → Field M) T) :
    Direct p q H 0 T := by
  obtain ⟨b,D,V,e,g,y,s⟩ := exact_initial z (zero_grid l M) r
  rw [end_unique e] at g
  let X : Atlas l M := Function.update (fun _ _ _ _ => 0) 0 (intervalRows D)
  let Y : Views l M := Function.update (fun _ _ _ => 0) 0 V
  have u : X 0 = intervalRows D := Function.update_self ..
  have v : Y 0 = V := Function.update_self ..
  refine ⟨0,Y,⟨c,a,⟨X,?_,?_,?_⟩,fun i hi => by omega,fun i hi => by omega⟩,
    fun i hi => by omega,?_⟩
  · intro a x j
    change cost _ (X 0 a x j) ≤ 1
    rw [u]
    exact g ((x,j),a)
  · rw [v]
    exact fun U h => (y U h).1
  · intro a x j
    change FieldSeries _ _ _ (X 0 a x j)
    rw [v,u]
    exact s a x j
  rw [v]
  exact fun U h => (y U h).2

#print axioms exact_initial
#print axioms zero_grid
#print axioms direct_zero
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
