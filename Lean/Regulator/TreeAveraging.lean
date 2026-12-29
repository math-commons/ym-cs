import ParentEdge
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

structure Weight (f : SU → ℝ) : Prop where
  measurable : Measurable f
  range : ∀ x, f x ∈ Set.Icc (0:ℝ) 1
  symmetric : ∀ x, f x⁻¹ = f x

variable {f : SU → ℝ}

namespace Node

def pick (x : Node M) := (x.parent,x.axis)

lemma end_pick (x : Node M) : Torus.step x.parent x.axis = x.val := step_down _ _

lemma inject : Function.Injective (pick (M := M)) := by
  intro x y e
  apply Subtype.ext
  rw [← end_pick x,← end_pick y]
  exact congrArg (fun a => Torus.step a.1 a.2) e

def atEdge (f : SU → ℝ) (U : Field M) (x : Node M) (g : Frames M) :=
  f (rotate g U x.pick)

lemma formula (k : Weight f) (U : Field M) (x : Node M) (g : Frames M) :
    atEdge f U x g = f (g x.val * (U x.pick)⁻¹ * (g x.parent)⁻¹) := by
  rw [atEdge,← k.symmetric,rotate,pick,end_pick]
  simp [_root_.mul_inv_rev,mul_assoc]

theorem order (a : Wide M) (h : Weight f) (U : Field M) :
    Order (atEdge f U) Subtype.val (fun x => height x.val) (∫ z, f z ∂haar) where
  measurable x := by
    simp_rw [show atEdge f U x = _ from funext (formula h U x)]
    exact h.measurable.comp (((measurable_pi_apply x.val).mul_const _).mul
      (measurable_pi_apply x.parent).inv)
  range x _ := h.range _
  average x g := by
    have d : x.parent ≠ x.val := ne_of_apply_ne height (decrease a x).ne
    simp_rw [formula h U x,hit_self,hit_off d]
    simpa only [one_mul,mul_assoc] using shift f h.measurable 1
      (g x.val * (U x.pick)⁻¹ * (g x.parent)⁻¹)
  leave x y n r z g := by
    have d : y.parent ≠ x.val := ne_of_apply_ne height ((decrease a y).trans_le r).ne
    have e : y.val ≠ x.val := fun k => n (Subtype.ext k)
    rw [formula h,formula h,hit_off e,hit_off d]

end Node

def allLinks (f : SU → ℝ) (U : Field M) := ∏ e, f (U e)

theorem rotate_meas : Measurable (Function.uncurry (rotate (N := M))) := by
  apply measurable_pi_lambda
  intro i
  exact (((measurable_pi_apply i.1).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_pi_apply (Torus.step i.1 i.2)).comp measurable_fst).inv

theorem all_meas (h : Weight f) : Measurable (allLinks f (M := M)) :=
  Finset.measurable_prod _ (fun i _ => h.measurable.comp (measurable_pi_apply i))

lemma all_bounds (h : Weight f) (U : Field M) : allLinks f U ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun _ _ => (h.range _).1),prod_le_one
    (fun _ _ => (h.range _).1) (fun _ _ => (h.range _).2)⟩

end
end YMCS.Torus.Vacuum.Forest
