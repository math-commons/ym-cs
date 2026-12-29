import LoopStepCanonicalVolume
/-!
# Total variation limits and projective consistency on the volume window
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving


open YMCS.Torus.ObservationGrid YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Real

variable {l : ℕ+} {τ γ D V a F R : ℝ} {k : ℤ} {M : Shape} {n : ℕ}
    {p : Axial.Setup l τ k} {m H : ℕ} {Q : ℝ} {x y z : ℝ}

/-- A volume window, with no condition on the shortest side. -/
def Inside (V : ℝ) (M : Shape) (F : ℝ) : Prop :=
  0 < F ∧ Forest.count M ≤ V*F^3

theorem Inside.scale (s : Inside V M F) (l : ℕ+) :
    Inside V (Cells.fine l M) (l.val*F) :=
  ⟨mul_pos (by positivity) s.1,(enlarge_window (a:=0) (V:=V) (F:=F) (M:=M)
    ⟨fun i => by rw [zero_mul]; positivity,s.2⟩ l).2⟩

theorem inside_lower {B : ℝ} (hb : 0 < B) (s : Inside V M F) (h : F ≤ B) :
    WindowSize B⁻¹ V F M := by
  refine ⟨fun i => ?_,s.2⟩
  have q : (1:ℝ) ≤ (M i).val := by exact_mod_cast (M i).property
  exact le_trans ((inv_mul_le_iff₀ hb).mpr (by simpa using h)) q

namespace VolumeBands
variable (g : VolumeBands l τ k V)
include g

theorem at_mesh (s : Inside V M F) :
    Tendsto (fun n => observedDensity l τ k n F M) atTop (𝓝 (observedLimit l τ k M F)) := by
  have h : CauchySeq (fun n => observedDensity l τ k n F M) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨d,w⟩ := g _ (inv_pos.mpr s.1) _ (half_pos he) _ s.1 F M
    refine ⟨d,fun n hn j hj => ?_⟩
    rw [dist_eq_norm]
    exact (w F le_rfl le_rfl (inside_lower s.1 s le_rfl) n j hn hj).trans_lt (half_lt_self he)
  obtain ⟨Z,v⟩ := cauchySeq_tendsto_of_complete h
  rw [observedLimit,v.limUnder_eq]
  exact v

theorem uniform {L B : ℝ} (u : 0 < L) (w : 0 < B) (M : Shape) :
    TendstoUniformlyOn (fun n F => observedDensity l τ k n F M) (observedLimit l τ k M)
      atTop {F | F ∈ Set.Icc L B ∧ Inside V M F} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨d,r⟩ := g _ (inv_pos.mpr w) _ (half_pos he) L u B M
  filter_upwards [eventually_ge_atTop d] with n hn F s
  refine lt_of_le_of_lt (le_of_tendsto ((g.at_mesh s.2).dist
    (tendsto_const_nhds (x := observedDensity l τ k n F M))) ?_) (half_lt_self he)
  filter_upwards [eventually_ge_atTop d] with j hj
  rw [dist_eq_norm]
  exact r F s.1.1 s.1.2 (inside_lower w s.2 s.1.2) j n hj hn

theorem consistent (s : Inside V M F) :
    passDensity l τ F M (observedLimit l τ k (Cells.fine l M) (l.val*F)) =
      observedLimit l τ k M F := by
  have w := tendsto_iff_norm_sub_tendsto_zero.mp (g.at_mesh (s.scale l))
  refine tendsto_nhds_unique ?_ ((g.at_mesh s).comp (tendsto_add_atTop_nat 1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) w
  simp only [Function.comp_apply,← pass_observed]
  exact pass_distance ..

end VolumeBands
end Canonical

end Step

#print axioms Step.Canonical.Inside.scale
#print axioms Step.Canonical.inside_lower
#print axioms Step.Canonical.VolumeBands.at_mesh
#print axioms Step.Canonical.VolumeBands.uniform
#print axioms Step.Canonical.VolumeBands.consistent

end YMCS.Torus.WilsonLoop.Time
