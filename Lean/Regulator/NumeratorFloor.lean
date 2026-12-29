import ExtraFloor
import NumeratorDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)

def margin : ℝ := (1/4)^13
lemma margin_pos : 0 < margin := by unfold margin; positivity

lemma lead_term (i : Axis) : Floor (x.lead 0 * x.ratio 0 i) margin := by
  choose r u f using ratio_floor x
  have lo : (1/4:ℝ)^3 ≤ ∏ j, r j := by
    have p := prod_le_prod (s := (univ : Finset Axis)) (f := fun _ => (1/4:ℝ))
      (g := r) (fun _ _ => by norm_num) (fun j _ => u j)
    simpa [Axis] using p
  refine ⟨(∏ j, r j)^4 * r i,?_,?_⟩
  · have m := mul_le_mul (pow_le_pow_left₀ (by norm_num) lo 4) (u i)
      (by norm_num) (by positivity)
    rw [← pow_mul,← pow_succ] at m
    exact m
  simp [lead,f]

lemma lower (h : 0 ≤ τ) (i : Axis) :
    Floor (x.num τ 0 i) (margin + (∑ j, ‖x.tile 0 j‖) * ‖x.extra τ 0 i‖) := by
  refine (lead_term x i).add ?_
  refine ⟨(∑ j, ‖x.tile 0 j‖) * ‖x.extra τ 0 i‖,le_rfl,?_⟩
  rw [mass,Complex.ofReal_mul,Complex.ofReal_sum]
  exact congrArg₂ (· * ·) (sum_congr rfl (fun j _ => (tile_floor x j |>.norm le_rfl).1))
    (extra_floor x τ h i |>.norm le_rfl).1

lemma num_zero (h : 0 ≤ τ) (i : Axis) :
    x.num τ 0 i = (‖x.num τ 0 i‖:ℂ) ∧ margin ≤ ‖x.num τ 0 i‖ := by
  have n : 0 ≤ (∑ j, ‖x.tile 0 j‖) * ‖x.extra τ 0 i‖ := by positivity
  have e := (lower x τ h i).norm (add_nonneg margin_pos.le n)
  exact ⟨e.1,(le_add_of_nonneg_right n).trans e.2⟩

end Datum
end
end YMCS.Torus.Schur.Window
