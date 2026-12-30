import WSignalArc
/-!
# A fixed bump with positive mass and uniform one-sided support on every grid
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace
namespace Signal
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}

def Support (θ : ℝ) (f : Bump) :=
  ∀ (N : Shape) (x : Plane.Base N), f.price N x ≠ 0 →
    x.1.val < θ*(N 0).val/4 ∧ x.2.val < θ*(N 1).val/4

lemma localized {V : Set Area} {z : Area} (u : IsOpen V) (h : z ∈ V) :
    ∃ f : Bump, 0 < f.mass ∧ ∀ y, y ∉ V → f.fn y = 0 := by
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp (u.mem_nhds h)
  let f : Bump := ⟨fun y => max 0 (1-dist y z/δ), by fun_prop,
    fun _ => le_max_left _ _,fun y => max_le zero_le_one
      (sub_le_self _ (div_nonneg dist_nonneg d.le))⟩
  refine ⟨f,f.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) f.nonneg (x:=z) ?_,?_⟩
  · simp [f]
  intro y h
  have l := le_of_not_gt (fun c : dist y z < δ => h (b c))
  exact max_eq_left (sub_nonpos.mpr ((one_le_div d).mpr l))

theorem window (d : 0 < θ) (v : θ < 1/2) :
    ∃ f : Bump, 0 < f.mass ∧ Support θ f := by
  let U := (excluded θ)ᶜ
  have o : IsOpen U := (excluded_closed θ).isOpen_compl
  have g : ((θ/8:ℝ):UnitAddCircle) ∈ U := interior d v
  obtain ⟨f,F,h⟩ := localized (o.prod o) (Set.mk_mem_prod g g)
  refine ⟨f,F,?_⟩
  intro N x b
  have m : chart N x ∈ Set.prod U U := by
    by_contra w
    exact b (by rw [Bump.price,h _ w,zero_div])
  exact ⟨lt_of_not_ge (fun q => m.1 (covered (N 0) x.1 q)),
    lt_of_not_ge (fun q => m.2 (covered (N 1) x.2 q))⟩

#print axioms localized
#print axioms window
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
