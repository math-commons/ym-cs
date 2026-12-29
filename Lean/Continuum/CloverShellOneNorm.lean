import CloverShellOrigin
/-! The centered absolute moment costs at most two phase factors. The bare clover costs one. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}

lemma ratio_pos (g : 0 ≤ β) (k : ℤ) (N : Shape) : 0 < ratio N β k :=
  zero_lt_one.trans_le (ratio_one_le g k N)

lemma total_variation (g : 0 ≤ β) (k : ℤ) (N : Shape) :
    variationOf β k (fun _ : Field N => 1) ≤ ratio N β k := by
  apply le_of_sq_le_sq _ (ratio_pos g k N).le
  have v := signed_avg g k (F:=fun _ : Field N => 1) continuous_const (fun _ => zero_le_one)
  obtain ⟨a,b⟩ := both_positive g k N
  simpa only [avg,mul_one,norm_mass a,norm_mass b] using v

lemma variation_shift (β : ℝ) (k : ℤ) (h : Continuous F) (d : ℂ) :
    variationOf β k (fun U => ‖F U-d‖) ≤
      variationOf β k (fun U => ‖F U‖) + variationOf β k (fun _ : Field N => 1) * ‖d‖ := by
  refine (variation_mono β k (F:=fun U => ‖F U-d‖) (G:=fun U => ‖F U‖+‖d‖)
    (h.sub continuous_const).norm (h.norm.add continuous_const) (fun _ => norm_sub_le _ _)).trans_eq ?_
  have b : Integrable (fun U => ‖density β k U‖ * ‖F U‖) (prior N) :=
    int_real ((density_continuous β k).norm.mul h.norm)
  simp only [variationOf,mul_add,mul_one]
  rw [integral_add b ((density_integrable β k).norm.mul_const _),integral_mul_const,
    add_div,div_mul_eq_mul_div]

def centeredY (β : ℝ) (k : ℤ) (x : Site N) (p : Label) (U : Field N) :=
  Y β U x p - target β k p x

theorem first_abs (g : 0 ≤ β) (h : PairHeat N β k B) (x : Site N) (p : Label) :
    variationOf β k (fun U => ‖centeredY β k x p U‖) ≤
      2 * ratio N β k * B * (1 + ratio N β k) := by
  refine (variation_shift β k (Y_continuous β x p) (target β k p x)).trans ?_
  have v := mul_le_mul (total_variation g k N) (target_heat g h x p)
    (norm_nonneg _) (ratio_pos g _ _).le
  exact (add_le_add (absolute_first g h x p) v).trans_eq (by ring)

end YMCS.Marked.Shell
end
