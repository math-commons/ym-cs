import RotationChart

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



variable (a b c : Vec) (ρ : ℝ) (i : Axis)

def remainder (s : ℝ) := ρ * rest (a+b+ -c) (quadratic a b (-c) (ρ*s)) (ρ*s) i

lemma cont_color : Continuous (fun m => (color m i).re) := by
  fin_cases i <;> simp [color] <;> fun_prop

lemma cont_den : Continuous (fun s => denom (quadratic a b (-c) (ρ*s)) (ρ*s)) := by
  have h : Continuous (fun s => quadratic a b (-c) (ρ*s)) :=
    (cts _ _ _).comp (continuous_const.mul continuous_id)
  unfold denom
  fun_prop

lemma denominator : denom (quadratic a b (-c) (ρ*0)) (ρ*0) ≠ 0 := by simp [denom]

lemma cont_rem : ContinuousAt (remainder a b c ρ i) 0 := by
  have h : Continuous (fun s => quadratic a b (-c) (ρ*s)) :=
    (cts _ _ _).comp (continuous_const.mul continuous_id)
  have g := (cont_color i).comp h
  unfold remainder rest
  apply ContinuousAt.const_mul
  apply ContinuousAt.div _ (cont_den a b c ρ).continuousAt (denominator a b c ρ)
  exact g.continuousAt.sub (by fun_prop)

theorem orbit (hρ : ρ ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), coord (curve a (ρ*s) * curve b (ρ*s) * (curve c (ρ*s))⁻¹).val i / ρ =
      s * (b i + (a i - c i) + s * remainder a b c ρ i s) := by
  filter_upwards [(cont_den a b c ρ).continuousAt.eventually_ne (denominator a b c ρ)] with s hs
  rw [rotated,ratio _ _ _ _ hs,remainder]
  simp only [Pi.add_apply,Pi.neg_apply]
  field_simp
  ring

end
end YMCS.Ward.Link
