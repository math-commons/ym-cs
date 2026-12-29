import SignedFiveVariation
/-! Near-unit total variation and exact normalization force a joint probability approximation. -/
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


variable {ι : Type} [Fintype ι]

lemma phase_identity (z : ℂ) :
    ‖z - (‖z‖ : ℂ)‖^2 = ‖z‖ * (2 * (‖z‖ - z.re)) := by
  have t := Complex.sq_norm z
  rw [Complex.normSq_apply] at t
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  nlinarith only [t]

lemma phase_sum (z : ι → ℂ) (h : ∑ j, z j = 1) :
    (∑ j, ‖z j - (‖z j‖ : ℂ)‖)^2 ≤
      (∑ j, ‖z j‖) * (2 * ((∑ j, ‖z j‖) - 1)) := by
  let d := fun j => 2 * (‖z j‖ - (z j).re)
  have b (j : ι) : 0 ≤ d j := mul_nonneg zero_le_two (sub_nonneg.mpr (Complex.re_le_norm _))
  have a := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt ‖z j‖)
    (fun j => Real.sqrt (d j))
  have q : (∑ j, d j) = 2 * ((∑ j, ‖z j‖) - 1) := by
    simp only [d,← Finset.mul_sum,sum_sub_distrib,← Complex.re_sum,h,Complex.one_re]
  simp only [Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (b _),q] at a
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
      (sum_le_sum fun j _ => ?_) 2) a
  rw [← Real.sqrt_mul (norm_nonneg _)]
  exact Real.le_sqrt_of_sq_le (phase_identity _).le

theorem approximate (z : ι → ℂ) (h : ∑ j, z j = 1) {ε : ℝ}
    (u : (∑ j, ‖z j‖) ≤ 1 + ε) :
    ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∑ j, ‖z j - (p j : ℂ)‖ ≤ Real.sqrt ((1+ε)*(2*ε)) + ε := by
  let T := ∑ j, ‖z j‖
  have a : 1 ≤ T := by simpa only [h,norm_one] using norm_sum_le univ z
  have b : 0 < T := zero_lt_one.trans_le a
  let p := fun j => ‖z j‖ / T
  have v : ∑ j, p j = 1 := by
    unfold p
    rw [← Finset.sum_div]
    exact div_self b.ne'
  refine ⟨p,fun j => div_nonneg (norm_nonneg _) b.le,v,?_⟩
  have c : ∑ j, ‖(‖z j‖ : ℂ) - p j‖ = T - 1 := by
    conv_rhs => rhs; rw [← v]
    unfold T
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg]
    exact sub_nonneg.mpr (div_le_self (norm_nonneg _) a)
  refine le_trans (sum_le_sum fun j _ =>
    norm_sub_le_norm_sub_add_norm_sub (z j) (‖z j‖ : ℂ) (p j)) ?_
  rw [sum_add_distrib,c]
  have g : T - 1 ≤ ε := by change T ≤ 1+ε at u; linarith
  exact add_le_add (Real.le_sqrt_of_sq_le ((phase_sum z h).trans
    (mul_le_mul u (mul_le_mul_of_nonneg_left g zero_le_two)
      (mul_nonneg zero_le_two (sub_nonneg.mpr a)) (b.le.trans u)))) g

theorem local_probability (k : ℤ) (h : L ∈ sizes) {w : Mesh 1 → ℕ} (a : narrow L w)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ∀ (ι : Type) [Fintype ι] (f : ι → Field o.sides → ℂ), Measurement (w o) f →
        ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
          ∑ j, ‖expectation (beta 1 o.a) k (f j) - (p j : ℂ)‖ ≤
            Real.sqrt ((1+ε)*(2*ε)) + ε := by
  filter_upwards [variation k h a e] with o q y I _ f b
  exact approximate _ (b.normal (beta_pos o).le k) (q y I f b)

end YMCS.Marked.Shell.LocalPhase
end
