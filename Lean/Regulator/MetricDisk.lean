import NumeratorFloor
import WeightedDefect

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)

lemma den_zero (h : 0 ≤ τ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Datum, δ ≤ ‖x.den τ 0‖ := by
  obtain ⟨K,p,u⟩ := common_upper τ
  have e := margin_pos
  refine ⟨margin/(K+margin),by positivity,?_⟩
  intro y
  let s := fun i => ‖y.tile 0 i‖
  let b := fun i => ‖y.num τ 0 i‖
  let w := fun i => ‖y.extra τ 0 i‖
  have a := weighted_defect s w b e p (fun _ => norm_nonneg _) (fun i =>
    ((lower y τ h i).norm (by positivity)).2) (u y)
    (fun i => e.trans_le (num_zero y τ h i).2)
  have r : y.den τ 0 = ((1 - ∑ i, s i * w i / b i : ℝ) : ℂ) := by
    rw [den,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [Complex.ofReal_div,Complex.ofReal_mul]
    exact congrArg₂ (· / ·) (congrArg₂ (· * ·) ((tile_floor y i).norm le_rfl).1
      ((extra_floor y τ h i).norm le_rfl).1) (num_zero y τ h i).1
  rw [r,Complex.norm_real,Real.norm_eq_abs]
  exact a.trans (le_abs_self _)

theorem den_uniform (h : 0 ≤ τ) : Uniform (fun y : Datum => y.den τ) := by
  refine (MeshCauchy.scalar (X := Datum) 1).sub (finite_sum (fun y : Datum => fun z i =>
    y.tile z i * y.extra τ z i / y.num τ z i) ?_)
  intro i
  exact ((tile_uniform i).mul (extra_uniform τ i)).div (num_uniform τ i)
    margin_pos (fun y => (num_zero y τ h i).2)

theorem metric_uniform (h : 0 ≤ τ) (i j : Axis) :
    Uniform (fun y : Datum => fun z => y.metric τ z i j) := by
  obtain ⟨δ,p,g⟩ := den_zero τ h
  have b := margin_pos
  refine lead_uniform.div (((num_uniform τ i).mul (num_uniform τ j)).mul (den_uniform τ h))
    (a := margin * margin * δ) (by positivity) ?_
  intro y
  simp only [norm_mul]
  exact mul_le_mul (mul_le_mul (num_zero y τ h i).2 (num_zero y τ h j).2 b.le (norm_nonneg _))
    (g y) p.le (by positivity)

end Datum
end
end YMCS.Torus.Schur.Window
