import TorusStressInstruments
import ExteriorCuts
/-! Ground multiplicity as a limit of finite-time heat measurements. The remainder begins at the first strictly smaller weight. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}

lemma relative_list (h : HeatList f X) :
    HeatList (fun t => f t - t * log (X 0)) (unitWeight X) := by
  refine ⟨fun j => (unit_bounds h j).1,
    fun _ _ m => div_le_div_of_nonneg_right (h.2.1 m) h.top.le,fun t p => ?_⟩
  rw [← mass_log h]
  exact heat_mass_sum h p

lemma Edge.split (m : Edge X d) (h : HeatList f X) (p : 0 < t) :
    heatMass f X t = (d:ℝ) + rest (unitWeight X) d t := by
  have a := (relative_list h).sides d p
  have b : (∑ i ∈ range d, unitWeight X i ^ t) = (d:ℝ) := by
    calc
      _ = ∑ _i ∈ range d, (1:ℝ) := sum_congr rfl fun i j => by
        rw [unitWeight,m.2.2 i (mem_range.mp j),div_self h.top.ne',one_rpow]
      _ = _ := by simp
  rw [mass_log h,← a,b]

theorem Edge.floor (m : Edge X d) (h : HeatList f X) (p : 0 < t) :
    (d:ℝ) + unitWeight X d ^ t ≤ heatMass f X t := by
  rw [m.split h p]
  exact add_le_add_right ((relative_list h).rest_lower d p) _

theorem Edge.mass_lower (m : Edge X d) (h : HeatList f X) (p : 0 < t) :
    (d:ℝ) ≤ heatMass f X t :=
  (le_add_of_nonneg_right (rpow_nonneg (unit_bounds h d).1 _)).trans (m.floor h p)

end YMCS.Marked.Stress
end
