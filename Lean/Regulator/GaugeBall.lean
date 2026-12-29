import ReadReal
import CenteredGerm

open Matrix Filter Finset
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
open AbsoluteSeries AbsoluteComposition Evaluation Scalar
noncomputable section
variable {M : Shape}

lemma nearChart (ρ : ℝ) : Tendsto (chart (M := M) ρ) (𝓝 1) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have h : Tendsto (fun U : Field M => (U j.1).val) (𝓝 1) (𝓝 1) :=
    (show Continuous (fun U : Field M => (U j.1).val) by fun_prop).tendsto 1
  have t (i k) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) k
  have g : Tendsto (fun U : Field M => (color (U j.1).val j.2).re) (𝓝 1) (𝓝 0) := by
    simp only [color]
    split_ifs
    · simpa [one_apply,Function.comp_def] using ((Complex.continuous_im.tendsto _).comp (t 0 0))
    · simpa [one_apply,Function.comp_def] using ((Complex.continuous_re.tendsto _).comp (t 0 1))
    · simpa [one_apply,Function.comp_def] using ((Complex.continuous_im.tendsto _).comp (t 0 1))
  have f := (((Complex.continuous_re.tendsto _).comp (t 0 0)).inv₀ (by simp [one_apply])).mul g
  simpa [chart,coord,Function.comp_def] using f.div_const ρ

def angular (ρ : ℝ) (U : Field M) := angles ρ (chart ρ U)

theorem inside (ρ : ℝ) : ∀ᶠ U : Field M in 𝓝 1, fitsUnit (angular ρ U) := by
  apply eventually_all.mpr
  intro j
  have p := nearChart (M := M) ρ
  have t : Continuous (fun u : Letter M → ℝ => radius ρ u j.1) := by
    unfold radius
    fun_prop
  have q : Tendsto (fun U : Field M => radius ρ (chart ρ U) j.1) (𝓝 1) (𝓝 0) := by
    simpa [radius,Function.comp_def] using (t.tendsto 0).comp p
  have h := ((tendsto_pi_nhds.mp p j).abs).eventually (gt_mem_nhds
    (show |(0 : Letter M → ℝ) j| < 1/2 by norm_num))
  filter_upwards [h,(q.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < 1 by norm_num))]
    with U hu hv
  rw [angular,angles,abs_mul]
  have hb := rad_bound (radius ρ (chart ρ U) j.1)
  have m : |rad (radius ρ (chart ρ U) j.1)| ≤ 2 := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  exact (mul_le_mul m hu.le (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma sides (ρ : ℝ) (c : SU) :
    ∀ᶠ p : Frames M × Field M in 𝓝 ((fun _ => c),1),
      fitsUnit (angular ρ (rotate p.1 p.2)) ∧ fitsUnit (angular ρ p.2) := by
  have h : Continuous (fun p : Frames M × Field M => rotate p.1 p.2) := by
    unfold rotate
    fun_prop
  have t := h.tendsto ((fun _ => c),1)
  have r : rotate (N := M) (fun _ => c) 1 = 1 := by ext; simp [rotate]
  rw [r] at t
  have q : Tendsto (@Prod.snd (Frames M) (Field M)) (𝓝 ((fun _ => c),1)) (𝓝 1) :=
    continuous_snd.tendsto _
  exact (t.eventually (inside ρ)).and (q.eventually (inside ρ))

end
end YMCS.Ward.Link
