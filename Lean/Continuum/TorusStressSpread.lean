import TorusStressGround
/-! The quadratic spread over one thermal step has three adjacent heat sums as coefficients. -/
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

def dispersion (f : ℝ → ℝ) (X : ℕ → ℝ) (t c : ℝ) :=
  heatMass f X (t+2) - 2*c*heatMass f X (t+1) + c^2*heatMass f X t

def spread (X : ℕ → ℝ) (t c : ℝ) (j : ℕ) :=
  unitWeight X j ^ t * (unitWeight X j - c)^2

lemma spread_nonneg (h : HeatList f X) (t c : ℝ) (j : ℕ) : 0 ≤ spread X t c j :=
  mul_nonneg (rpow_nonneg (unit_bounds h j).1 _) (sq_nonneg _)

lemma spread_identity (h : HeatList f X) (p : 0 < t) (c : ℝ) :
    HasSum (spread X t c) (dispersion f X t c) := by
  have a := heat_mass_sum h (show 0 < t+2 by linarith)
  have b := heat_mass_sum h (show 0 < t+1 by linarith)
  refine ((a.sub (b.mul_left (2*c))).add ((heat_mass_sum h p).mul_left (c^2))).congr_fun
    fun i => ?_
  unfold spread
  rw [Real.rpow_add_of_nonneg (unit_bounds h i).1 p.le (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_add_of_nonneg (unit_bounds h i).1 p.le zero_le_one,rpow_one,rpow_two]
  ring

lemma spread_le (h : HeatList f X) (p : 0 < t) (c : ℝ) (j : ℕ) :
    spread X t c j ≤ dispersion f X t c := by
  have a := spread_identity h p c
  exact (a.summable.le_tsum j (fun i _ => spread_nonneg h t c i)).trans_eq a.tsum_eq

lemma dispersion_nonneg (h : HeatList f X) (p : 0 < t) (c : ℝ) :
    0 ≤ dispersion f X t c :=
  (spread_nonneg h t c 0).trans (spread_le h p c 0)

end YMCS.Marked.Stress
end
