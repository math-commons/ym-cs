import SU5TransferShift
/-! Allocate the absolute-mass ratio only to the remainder of a local decomposition. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.Unpaired
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q : ι → Mesh 1}


variable {n : ℕ}

lemma pieces_int (β : ℝ) (k : ℤ) (x : Fin n → Site N) (c : Fin n → ℂ) (f : Fin n → Probe) :
    Integrable (fun U => density β k U * pieces x c f U) (prior N) := by
  have b : (fun U => density β k U * pieces x c f U) = fun U =>
      ∑ j, c j * (density β k U * patch (x j) (f j) U) := by
    funext U
    rw [pieces,mul_sum]
    exact sum_congr rfl (fun j _ => mul_left_comm _ _ _)
  rw [b]
  exact integrable_finsetSum _ fun j _ => (patch_int β k (x j) (f j)).const_mul _

lemma residual_cost (g : 0 ≤ β) {F H : Field N → ℂ} {η : ℝ}
    (a : Integrable (fun U => density β k U * F U) (prior N))
    (b : Integrable (fun U => density β k U * H U) (prior N))
    (d : ∀ U, ‖F U - H U‖ ≤ η) :
    ‖expectation β k F - expectation β k H‖ ≤
      η * ((Laws.start N β k).mass / (Z N β k).re) := by
  rw [expectation,expectation,← sub_div,← integral_sub a b,norm_div,← mul_div_assoc]
  have q := (strict_trace N g k).2
  refine (div_le_div_of_nonneg_left (norm_nonneg _) q (Complex.re_le_norm _)).trans
    (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) q.le)
  change _ ≤ η * ∫ U : Field N, ‖density β k U‖ ∂prior N
  rw [← integral_const_mul]
  refine integral_mono (a.sub b).norm ((density_integrable β k).norm.const_mul η) fun U => ?_
  change ‖density β k U * F U - density β k U * H U‖ ≤ η * ‖density β k U‖
  rw [← mul_sub,norm_mul,mul_comm η]
  exact mul_le_mul_of_nonneg_left (d U) (norm_nonneg _)

/-- Uniform over all finite lists, all anchors, and all complex coefficients. -/
theorem local_decomposition (k : ℤ) (h : L ∈ sizes) {r : Mesh 1 → ℕ} (w : narrow L r)
    {ε : ℝ} (e : 0 < ε) :
    ∃ A R : ℝ, ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ (n : ℕ) (x : Fin n → Site o.sides) (c : Fin n → ℂ) (f : Fin n → Probe),
      (∀ j t, block (r o) t (f j)) → ∀ (F : Field o.sides → ℂ) (η : ℝ), 0 ≤ η →
      Integrable (fun U => density (beta 1 o.a) k U * F U) (prior o.sides) →
      (∀ U, ‖F U - pieces x c f U‖ ≤ η) →
      ‖expectation (beta 1 o.a) k F‖ ≤ (∑ j, ‖c j‖) * Real.exp ε +
        η * Real.exp (A + R * (Forest.count o.sides / (beta 1 o.a)^3) * beta 1 o.a) := by
  obtain ⟨A,R,b⟩ := mesh_variation k h (Q := id) tendsto_id
  refine ⟨A,R,?_⟩
  filter_upwards [b,local_unit k h w e] with o a u n x c f z F η p i d
  have l := residual_cost (beta_pos o).le i (pieces_int _ k x c f) d
  refine (norm_le_norm_sub_add (expectation (beta 1 o.a) k F)
    (expectation (beta 1 o.a) k (pieces x c f))).trans ?_
  rw [add_comm]
  refine add_le_add ?_ (l.trans (mul_le_mul_of_nonneg_left a p))
  rw [pieces_eq,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,patch_norm]
  exact mul_le_mul_of_nonneg_left (u _ (z j)) (norm_nonneg _)

end YMCS.Marked.Shell.Unpaired
end
