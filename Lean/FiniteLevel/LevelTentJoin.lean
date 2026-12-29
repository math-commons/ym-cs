import LevelTentPaths
/-!
# Balanced detours between consecutive endpoints of the anchor paths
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
def Next (f g : Box) (i : Axis) := ∀ j, g j = f j + if i = j then 1 else 0

lemma Next.endAt (z₀ : Next f f₀ i₀) :
    select x m f₀ = Torus.step (select x m f) i₀ := by
  funext j
  simp only [select,z₀ j,Torus.step,Pi.add_apply,Nat.cast_add]
  by_cases e : i₀ = j
  · subst j
    simp only [ite_true,Nat.cast_one,Pi.single_eq_same]
    abel
  simp [e]

lemma Next.closed (z₀ : Next f f₀ i₀) (V : Field M) (m : ℕ) :
    (links V).balanced ((trek m f ++ [(i₀,false)]) ++ (links V).backward (trek m f₀)) := by
  have back (i : Dir) : ((links V).backward (trek m f₀)).count i =
      (trek m f₀).count ((links V).rev i) := by
    have z := List.count_map_of_injective (trek m f₀).reverse (links V).rev
      (links V).invol.injective ((links V).rev i)
    rw [(links V).invol i,List.count_reverse] at z
    exact z
  have eqBEq : @instBEqOfDecidableEq Dir _ = (inferInstance : BEq Dir) := by
    ext a b
    simp
  unfold Links.balanced
  rw [eqBEq]
  rintro ⟨j,b⟩
  simp only [List.count_append,back]
  have a₁ := trek_count m f j
  have a₂ := trek_count m f₀ j
  have a₃ := z₀ j
  by_cases e : i₀ = j
  · subst j
    cases b <;> simp [Torus.links] at a₃ ⊢ <;> omega
  cases b <;> simp [Torus.links,e] at a₃ ⊢ <;> omega

#print axioms Next.endAt
#print axioms Next.closed

end Tent

end YMCS.Level.PureGuard
