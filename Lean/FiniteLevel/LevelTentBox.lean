import LevelTentFold
/-!
# A periodic map to a centered box preserving internal edges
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
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
def snap (x y : Site M) (m : ℕ) : Box := fun i => fold m (y i - x i)
def Close (x y : Site M) (j : ℕ) := ∀ i, (y i - x i).valMinAbs.natAbs ≤ j

theorem snap_bdd (x y : Site M) (m : ℕ) : Within (snap x y m) m m :=
  ⟨fun _ => Nat.le_add_left _ _,fun _ => (min_le_left _ _).trans_eq (two_mul _)⟩

theorem Close.ranged (w₀ : ∀ i, 4*m ≤ (M i).val) (v₀ : Close x x₀ j) (cut : j ≤ m) :
    Within (snap x x₀ m) m j ∧ select x m (snap x x₀ m) = x₀ := by
  have e (i : Axis) : (snap x x₀ m i : ℤ) = (x₀ i - x i).valMinAbs + m :=
    fold_middle (w₀ i) _ ((v₀ i).trans cut)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have := e i
    have := v₀ i
    omega
  · intro i
    have := e i
    have := v₀ i
    omega
  funext i
  rw [select,← Int.cast_natCast,e i,Int.cast_add,ZMod.coe_valMinAbs,Int.cast_natCast]
  abel

lemma beside (x y : Site M) (i : Axis) (m : ℕ) :
    let u := snap x y m
    let v := snap x (Torus.step y i) m
    u = v ∨ Next u v i ∨ Next v u i := by
  let u := snap x y m
  let v := snap x (Torus.step y i) m
  have same (j : Axis) (ne : i ≠ j) : v j = u j := by simp [u,v,snap,Torus.step,ne]
  have h : v i ≤ u i + 1 ∧ u i ≤ v i + 1 := by
    simpa [u,v,snap,Torus.step,add_sub_right_comm] using fold_step m (y i - x i)
  rcases (show u i = v i ∨ v i = u i + 1 ∨ u i = v i + 1 by omega) with a|a|a
  · exact Or.inl (funext fun j => if e : i = j then e ▸ a else (same j e).symm)
  · refine Or.inr (Or.inl ?_)
    intro j
    by_cases e : i = j
    · subst j; simpa using a
    simpa [e] using same j e
  refine Or.inr (Or.inr ?_)
  intro j
  by_cases e : i = j
  · subst j; simpa using a
  simpa [e] using (same j e).symm

#print axioms snap_bdd
#print axioms Close.ranged
#print axioms beside

end Tent

end YMCS.Level.PureGuard
