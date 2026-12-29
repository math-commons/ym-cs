import SignedFiveCollection
/-! Local mark restrictions at superpolynomial accuracy on the full physical approach. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {l c : ℝ}

theorem joint_window (k : ℤ) (h : L ∈ sizes) (w : 0 < n) (p : 0 < l) (d : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ (x : Fin n → Site o.sides) (v : ℝ), c * MarkFlow.radius (beta 1 o.a/l) ≤ v →
        Joint (beta 1 o.a) k x v C (o.a^(j+1)) := by
  obtain ⟨B,b,q⟩ := all_products k h w
  refine ⟨baseBound n B,base_ge n b.le,fun j => ?_⟩
  have t := (spacing L).const_mul (2*(baseBound n B+1))
  have e := (spacing L).pow (j+1+1)
  rw [mul_zero] at t
  rw [zero_pow (by omega)] at e
  filter_upwards [q,(large_beta (r:=id) (spacing L)).eventually (price_drop p d w B (j+1+1)),
    t.eventually (gt_mem_nhds zero_lt_one),
    e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with o g z l₀ u₀ x v a
  have n₀ := mul_nonneg d.le (MarkFlow.radius_nn (div_pos (beta_pos o) p))
  have l₁ := z _ a
  have y := o.pos
  rw [id_eq,show 4/beta 1 o.a = o.a by rw [beta,mul_one]; field_simp] at l₁
  apply g.joint b x (beta_pos o).le (n₀.trans a) l₁ u₀.le
  rw [pow_succ _ (j+1)]
  have f : 2 * (baseBound n B+1)*o.a ≤ 1 := l₀.le
  linarith only [mul_le_mul_of_nonneg_right f (pow_pos y (j+1)).le]

lemma Joint.bound (g : Joint β k x v C u) (d : u ≤ 1) (h : ∀ j, Box 7 (A j)) :
    ‖law β k x v (scatter x A)‖ ≤ C+1 := by
  have e := norm_sub_norm_le (law β k x v (scatter x A)) (expectation β k (scatter x A))
  linarith only [e,g.raw _ h,g.close _ h,d]

end YMCS.Marked.Shell.LocalPhase
end
