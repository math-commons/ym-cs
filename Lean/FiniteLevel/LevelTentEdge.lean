import LevelTentBox
/-!
# Interior transport along an original forward edge with a local radius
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
def frame (V : Field M) (x : Site M) (m : ℕ) : Frames M :=
  fun y => carryTo V x m (snap x y m)

lemma Close.along (e : Close x x₀ j) (i : Axis) :
    Close x (Torus.step x₀ i) (j+1) := by
  intro t
  by_cases h₁ : i = t
  · subst t
    simp only [Torus.step,Pi.add_apply,Pi.single_eq_same,add_sub_right_comm]
    exact ((ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)).trans
      (Nat.add_le_add (e i) one_bound)
  simpa [Torus.step,h₁] using (e t).trans (Nat.le_succ j)

theorem Close.edge (e : Close x x₀ j) (i : Axis) (w₀ : ∀ t, 4*m ≤ (M t).val)
    (cut : j < m) : Next (snap x x₀ m) (snap x (Torus.step x₀ i) m) i := by
  have eq (y : Site M) (hy : Close x y (j+1)) : (snap x y m i : ZMod (M i).val) =
      y i + m - x i := by
    have v₀ := congrFun (hy.ranged w₀ cut).2 i
    rw [select] at v₀
    rw [← v₀]
    abel
  have e₁ : Close x x₀ (j+1) := fun t => (e t).trans (Nat.le_succ j)
  intro t
  by_cases h₁ : i = t
  · subst t
    have ee : (snap x (Torus.step x₀ i) m i : ZMod (M i).val) =
        ↑(snap x x₀ m i + 1) := by
      rw [eq _ (e.along i),Nat.cast_add,eq _ e₁,Nat.cast_one]
      simp only [Torus.step,Pi.add_apply,Pi.single_eq_same]
      abel
    have hh := w₀ i
    have hh₁ := (snap_bdd x x₀ m).2 i
    have hh₂ := (snap_bdd x (Torus.step x₀ i) m).2 i
    have key := congrArg ZMod.val ee
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at key
    simpa using key
  simp [snap,Torus.step,h₁]

#print axioms Close.along
#print axioms Close.edge

end Tent

end YMCS.Level.PureGuard
