import LevelTentEdge
/-!
# A global chart constraint and a sharper bound at each interior edge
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
theorem interior (e : Close x x₀ j) (i : Axis) (w₀ : ∀ t, 4*m ≤ (M t).val)
    (cut : j < m) (he : 0 ≤ ε) (nb : Torus.near V x (6*(j+1)+3) ε) :
    op.d ((rotate (frame V x m) V) (x₀,i)) 1 ≤ (6*((j+1:ℕ):ℝ)+1)^2 * ε := by
  have z₀ := (e.edge i w₀ cut).across
    (Close.ranged (x:=x) (x₀:=x₀) w₀ (fun t => (e t).trans (Nat.le_succ j)) cut).1
    ((e.along i).ranged w₀ cut).1 he nb
  rw [(e.ranged w₀ cut.le).2] at z₀
  rw [rotate,← op.right (frame V x m (Torus.step x₀ i))]
  simp only [mul_assoc,inv_mul_cancel,one_mul,mul_one]
  exact z₀

theorem extended (small : Small r V) (he : 0 ≤ ε) (nb : Torus.near V x (6*m+3) ε)
    (room : (6*(m:ℝ)+1)^2 * ε ≤ r) :
    Small (3*r) (rotate (frame V x m) V) := by
  rintro ⟨y,i⟩
  have hr₀ : 0 < r := lt_of_le_of_lt (norm_nonneg _) (small (y,i))
  have go (f g : Box) (hf : Within f m m) (hg : Within g m m) (next : Next f g i) :
      op.d (carryTo V x m f) (carryTo V x m g) < 2*r := by
    have h₁ := (next.across hf hg he nb).trans room
    refine (op.triangle _ (carryTo V x m f * V (select x m f,i)) _).trans_lt ?_
    have h₂ : op.d (carryTo V x m f) (carryTo V x m f * V (select x m f,i)) < r := by
      have hh := op.left (carryTo V x m f) (V (select x m f,i)) 1
      rw [mul_one] at hh
      exact (norm_sub_rev _ _).trans_lt (hh.trans_lt (small _))
    linarith
  have a₁ : op.d (frame V x m y) (frame V x m (Torus.step y i)) < 2*r := by
    rcases beside x y i m with a|a|a
    · unfold frame
      rw [a,op.zero]
      positivity
    · exact go _ _ (snap_bdd _ _ _) (snap_bdd _ _ _) a
    exact (norm_sub_rev _ _).trans_lt (go _ _ (snap_bdd _ _ _) (snap_bdd _ _ _) a)
  change op.d (frame V x m y * V (y,i) * (frame V x m (Torus.step y i))⁻¹) _ < _
  rw [← op.right (frame V x m (Torus.step y i)),mul_assoc,inv_mul_cancel,mul_one,one_mul]
  refine (op.triangle _ (frame V x m y) _).trans_lt ?_
  have hh := op.left (frame V x m y) (V (y,i)) 1
  rw [mul_one] at hh
  rw [hh]
  linarith only [a₁,small (y,i)]

#print axioms interior
#print axioms extended

end Tent

end YMCS.Level.PureGuard
