import CloverShellAbsolute
/-! Apply the log-free local energy estimate to the bare target and the actual reference-subtracted diagonal. -/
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

lemma norm_expect (β : ℝ) (k : ℤ) (F : Field N → ℂ) :
    ‖expectation β k F‖ ≤ variationOf β k (fun U => ‖F U‖) := by
  rw [expectation,norm_div,variationOf]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_mul] using norm_integral_le_integral_norm
    (μ:=prior N) (fun U => density β k U * F U)

lemma target_heat (g : 0 ≤ β) (h : PairHeat N β k B) (x : Site N) (p : Label) :
    ‖target β k p x‖ ≤ 2 * ratio N β k * B :=
  (norm_expect β k _).trans (absolute_first g h x p)

theorem first_scale (k : ℤ) : ∃ B : ℝ, 0 < B ∧ ∀ L ∈ sizes,
    ∀ᶠ r : Mesh 1 in approach thermalNode L,
      |firstReal k r| * r.a^3 ≤
        2 * (ratio r.sides (beta 1 r.a) k + ratio (cube r.ref) (beta 1 r.a) k) * B := by
  obtain ⟨B,h,q⟩ := tight k
  refine ⟨B,h,fun L w => ?_⟩
  filter_upwards [q L w] with r e
  have a := (beta_pos r).le
  have t := (Complex.abs_re_le_norm _).trans
    (target_heat a e.1 (0 : Site r.sides) (diag 0))
  have d := (Complex.abs_re_le_norm _).trans
    (target_heat a e.2 (0 : Site (cube r.ref)) (diag 0))
  have y := pow_pos r.pos 3
  rw [firstReal,abs_div,abs_of_pos y,div_mul_cancel₀ _ y.ne']
  exact (abs_sub _ _).trans ((add_le_add t d).trans_eq (by ring))

theorem pure_scale : ∃ B : ℝ, 0 < B ∧ ∀ L ∈ sizes,
    ∀ᶠ r : Mesh 1 in approach thermalNode L, |firstReal 0 r| * r.a^3 ≤ B := by
  obtain ⟨B,h,q⟩ := first_scale 0
  refine ⟨4*B,by positivity,fun L w => ?_⟩
  filter_upwards [q L w] with r e
  rw [ratio_zero _ (beta_pos r).le,ratio_zero _ (beta_pos r).le] at e
  linarith

end YMCS.Marked.Shell
end
