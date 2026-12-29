import TorusStressShortField
import ExteriorThermal
import LevelDecay
/-! Normalize the scalar spectrum by its largest entry. Equal ground weights are all kept. -/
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

def unitWeight (X : ℕ → ℝ) (j : ℕ) := X j / X 0

def heatMass (f : ℝ → ℝ) (X : ℕ → ℝ) (t : ℝ) := exp (f t) / X 0 ^ t

lemma unit_top (h : HeatList f X) : unitWeight X 0 = 1 := div_self h.top.ne'

lemma unit_bounds (h : HeatList f X) (i : ℕ) :
    0 ≤ unitWeight X i ∧ unitWeight X i ≤ 1 :=
  ⟨div_nonneg (h.1 i) h.top.le,(div_le_one h.top).mpr (h.2.1 (Nat.zero_le i))⟩

lemma normalized (h : HeatList f X) (i : ℕ) (t : ℝ) :
    thermal X t i = (unitWeight X i)^t := (Real.div_rpow (h.1 i) h.top.le _).symm

lemma heat_mass_sum (h : HeatList f X) (p : 0 < t) :
    HasSum (fun i => unitWeight X i ^ t) (heatMass f X t) := by
  simpa only [← normalized h,heatMass] using thermal_sum h p

theorem mass_ge (h : HeatList f X) (p : 0 < t) : 1 ≤ heatMass f X t := by
  have q := heat_mass_sum h p
  rw [← q.tsum_eq]
  have y := q.summable.le_tsum 0 (fun i _ => rpow_nonneg (unit_bounds h i).1 _)
  simpa [unit_top h] using y

theorem mass_decrease (h : HeatList f X) (p : 0 < t) (b : t ≤ u) :
    heatMass f X u ≤ heatMass f X t := by
  refine hasSum_le (fun i => ?_) (heat_mass_sum h (p.trans_le b)) (heat_mass_sum h p)
  rcases (unit_bounds h i).1.eq_or_lt with m|m
  · rw [← m,zero_rpow p.ne',zero_rpow (p.trans_le b).ne']
  exact rpow_le_rpow_of_exponent_ge m (unit_bounds h i).2 b

end YMCS.Marked.Stress
end
