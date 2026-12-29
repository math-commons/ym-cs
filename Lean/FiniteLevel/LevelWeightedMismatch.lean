import LevelWeightedShift
/-!
# The physical mismatch term at later depths
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
variable (b : Bound s W) (c : Small s.η U)
variable {η : ℝ} (g : ChartSize s.ρ η) (e : Small η V)
  (p : 0 ≤ z) (k : z ≤ s.limit)
include b c g e p k
theorem mismatch :
    ∃ L : Site M → Axis → HighSeries l M,
      (∀ x i, BoundAt s (start l x) (L x i) (onMismatch s)) ∧
      ∀ (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) x i,
        evaluate (unitPoint u h) (L x i) =
          ↑(defect (lag l M (shifted W U (s.σ*z) u) V (x,i))) := by
  obtain ⟨D,bD⟩ := loss_local l M (scaledSite l) unit_step
    (fun i => resize (1/(l.val:ℝ)) (sourceSite l M i))
    (innerSite l M) (outerSite l M) (by intros; rfl) (by intros; rfl) s.disk.hp s.outer
  have hl (x : Site M) (i : Axis) : YMCS.AbsoluteComposition.Local (D (x,i))
      (sourceSite l M) (locate (start l x)) (13*l.val)
      (lossAt l M (innerSite l M) (outerSite l M) s.ρ (x,i)) := by
    refine ⟨(bD (x,i)).2.1,?_⟩
    intro u v t
    apply (bD (x,i)).2.2
    intro j hj
    rw [scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div,inv_mul_le_iff₀ (by positivity)] at hj
    apply t
    exact hj.trans_eq (mul_comm _ _)
  have d (x : Site M) (i : Axis) := local_row (markAt l M) s.disk.data.pos.le
    (by positivity : (0:ℝ) ≤ 13*l.val) (bD (x,i)).1 (hl x i) (fit_pair b c g e p k)
  refine ⟨_,fun x i => (d x i).1,?_⟩
  intro u h x i
  obtain ⟨ha,hb,hc,hd⟩ := values_pair b c g e p k u h
  rw [(d x i).2.1 _ _ ha hb,lossAt,hc,hd]

#print axioms mismatch

end Weighted

end YMCS.Level.PureGuard
