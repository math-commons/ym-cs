import LevelMomentJoint
/-!
# Signed paths from an anchor to the sites of a centered box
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
def trek (m : ℕ) (f : Box) := Cells.ordered f (fun _ => m)
def select (x : Site M) (m : ℕ) (f : Box) : Site M := fun i => x i + f i - m
def carryTo (V : Field M) (x : Site M) (m : ℕ) (f : Box) :=
  (links V).along x (trek m f)

theorem trek_end (V : Field M) (x : Site M) (m : ℕ) (f : Box) :
    (links V).endAt x (trek m f) = select x m f := by
  change x + YMCS.TreeQuotient.offset (Prediction.d M) (Cells.ordered f (fun _ => m)) = _
  rw [ordered_offset]
  funext i
  simp only [Pi.add_apply,select,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,Prediction.d]
  rw [sum_eq_single i]
  · simp [nsmul_eq_mul,← add_sub_assoc]
  · intro j _ ne
    rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero,smul_zero,sub_self]
  · simp

lemma trek_len (f : Box) (m j : ℕ) (lo : ∀ i, m ≤ f i + j) (hi : ∀ i, f i ≤ m + j) :
    (trek m f).length ≤ 3*j := by
  simp only [trek,Cells.ordered,axisWord,List.length_append,List.length_replicate]
  have := lo 0
  have := lo 1
  have := lo 2
  have := hi 0
  have := hi 1
  have := hi 2
  omega

lemma trek_count (m : ℕ) (f : Box) (i : Axis) :
    (trek m f).count (i,false) + m = (trek m f).count (i,true) + f i := by
  fin_cases i <;> simp [trek,Cells.ordered,axisWord,List.count_replicate] <;> omega

#print axioms trek_end
#print axioms trek_len
#print axioms trek_count

end Tent

end YMCS.Level.PureGuard
