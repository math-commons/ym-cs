import LevelTentSeries
/-!
# Small links stay small under the four spins and cost two weighted coordinates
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
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
structure Radius (ρ h r : ℝ) : Prop where
  pos : 0 < r
  high : 3*r ≤ 1
  inChart : ∀ {M : Shape} {V : Field M}, Small (3*r) V →
    ‖Vacuum.coord V‖ ≤ ρ ∧ lift (Vacuum.coord V) = V
  inSmall : ∀ {M : Shape} {v : Space M}, ‖v‖ ≤ h → Small r (lift v)

theorem radius (hy : 0 < ρ) :
    ∃ h₀ r, 0 < h₀ ∧ ∀ h, h ≤ h₀ → Radius ρ h r := by
  obtain ⟨q,hq,chart⟩ := from_link hy
  let r := min q 1/3
  have hr : 0 < r := by unfold r; positivity
  have h₁ : 3*r ≤ q := by unfold r; linarith only [min_le_left q 1]
  have h₂ : 3*r ≤ 1 := by unfold r; linarith only [min_le_right q 1]
  obtain ⟨h₀,hp,small⟩ := inside hr
  refine ⟨h₀,r,hp,fun h hh => ⟨hr,h₂,?_,?_⟩⟩
  · intro M V e
    have y := chart (small_mono e h₁)
    exact ⟨y.1.le,y.2.1⟩
  exact fun hv => small (hv.trans hh)

lemma op_pos (g : SU) : 0 ≤ op.d g 1 := norm_nonneg _

lemma spun (V : Field M) (p : Fin 4) (e : Site M × Axis) :
    op.d ((rotate (halfSpin p) V) e) 1 = op.d (V e) 1 := by
  have q₀ (g : SU) : (op.d g 1)^2 = 2 * defect g := wilson_norm _
  have v₀ : defect ((rotate (halfSpin p) V) e) = defect (V e) :=
    spin_defect (palette p) (V e)
  exact (sq_eq_sq₀ (op_pos _) (op_pos _)).mp (by rw [q₀,q₀,v₀])

theorem Radius.angles (z₀ : Radius ρ h r) (small : Small (3*r) V)
    (p : Fin 4) (i : AngleSlot M) :
    |unpack (turnPoint V p) i| ≤ 2 * op.d (V i.1) 1 := by
  have q₀ (g : SU) : (op.d g 1)^2 = 2 * defect g := wilson_norm _
  have y := spin_defect (palette p) (V i.1)
  have e : defect ((rotate (halfSpin p) V) i.1) = defect (V i.1) := y
  have v₀ := pow_le_pow_left₀ (op_pos _) ((small i.1).le.trans z₀.high) 2
  rw [q₀] at v₀
  refine (Combined.get_bound _ _ (e.trans_le (by linarith only [v₀]))).trans_eq ?_
  rw [e,← q₀,Real.sqrt_sq (op_pos _)]

#print axioms radius
#print axioms spun
#print axioms Radius.angles

end Tent

end YMCS.Level.PureGuard
