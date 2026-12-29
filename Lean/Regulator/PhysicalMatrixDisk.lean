import PhysicalDisk
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving
variable {Z : SeriesMat l M} {T₀ : Op l M} {Λ θ L D₀ : ℝ}
variable (R : MixedRecipe s.b y) (hb : 0 < β) (f : Models F s.b β τ A)
    (p : 0 < t) (a : t ≤ 1/2)
    (c : LocalChoice B E s.next.q s.d hr s.σ (s.b/4) t X)
    (z : FitsHessian l r m s y)

include R hb f p a c z
theorem at_center_matrix (v : AngleSlot M → ℝ) (hv : Propagation.Box v)
    (v₀ : Small s.next.q (lift (atField (halfWidth s) v)))
    (W : Form (leftAction E (atField (halfWidth s) v))) :
    YMCS.Jacobian.read (unitPoint v hv) (HessianAt R F X s.σ t) = mat W.op :=
  hessian_evaluation R hb f p a s.factor s.next.real c z.1 v hv rfl v₀ W

variable (kin : Kinetic E (m/2) (H+m/2) s.next.q (r/4) D)
include kin

theorem read_smaller (pd : 0 < d) (ed : d ≤ 1) (u : InsideDisk s.next (halfWidth s*d)) :
    ReadsForms E (halfWidth s*d) (m/2) (H+m/2)
      (expandAt d (HessianAt R F X s.σ t)) := by
  intro v hv
  rw [radial_at,read_scaled_matrix hv pd ed]
  have w := interior_region (u hv)
  rw [radial_at] at w
  obtain ⟨W,h⟩ := (kin.matched.2.2.1 _ w).2
  exact ⟨W,h,at_center_matrix R hb f p a c z _ (scale_box v hv pd ed) w W⟩

theorem vacuum_matrix :
    ∃ T : Op l M, T.IsSymmetric ∧ HighForm.Series.Bounds T (m/2) (H+m/2) ∧
      Moment (anchor l M) T (r/4) D ∧
      ∀ h : Propagation.Box (0 : AngleSlot M → ℝ),
        YMCS.Jacobian.read (unitPoint 0 h) (HessianAt R F X s.σ t) = mat T := by
  have v : Small s.next.q (lift (atField (halfWidth s) (0:AngleSlot M → ℝ))) := by
    simpa [atField,lift_zero] using small_one (M := M) s.next.real
  obtain ⟨W,w⟩ := (kin.matched.2.2.1 _ v).2
  exact ⟨W.op,W.symm,w,kin.weighted _ v W,fun h => at_center_matrix R hb f p a c z 0 h v W⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
