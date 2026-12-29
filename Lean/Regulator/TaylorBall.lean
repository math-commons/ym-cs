import SmallTaylor

open Finset Filter Topology
open scoped ContDiff Classical NNReal ENNReal
namespace YMCS.LocalTaylor
open AbsoluteSeries AbsoluteComposition Evaluation MeanSeries
noncomputable section
variable {I : Type} [Fintype I]

def Realizes (f : (I → ℝ) → ℂ) (ρ : ℝ) (T : Series I) :=
  ∀ (v : I → ℝ) (h : ∀ i, |v i| ≤ 1), evaluate (unitPoint v h) T = f (ρ • v)

variable {f : (I → ℝ) → ℂ} {p : FormalMultilinearSeries ℝ (I → ℝ) ℂ} {r : ℝ≥0∞}

lemma realizes {ρ : ℝ} {T : Series I} (h : HasFPowerSeriesOnBall f p 0 r)
    (lo : 0 ≤ ρ) {s : ℝ≥0} (u : ρ ≤ s) (l : s < r)
    (t : HasSum (fun n => homogeneous (p n) ρ) T) : Realizes f ρ T := by
  intro v a
  have b : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
    rw [Real.norm_eq_abs]; exact a _)
  have e : ρ • v ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    refine lt_of_le_of_lt ?_ l
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg lo]
    exact (mul_le_of_le_one_right lo b).trans u
  have k := (test (unitPoint v a)).hasSum t
  change HasSum (fun n => evaluate (unitPoint v a) (homogeneous (p n) ρ)) _ at k
  simp only [homogeneous_eval] at k
  exact k.unique (by simpa only [zero_add] using h.hasSum e)

lemma small_bound (h : HasFPowerSeriesOnBall f p 0 r) (z : f 0 = 0) {ρ s a : ℝ}
    (lo : 0 ≤ ρ) (u : (Fintype.card I:ℝ) * ρ ≤ s*a) (b : 0 ≤ s)
    (t : 0 ≤ a) (e : a ≤ 1) (n : ℕ) :
    ‖homogeneous (p n) ρ‖ ≤ ‖p n‖ * s^n * a := by
  by_cases q : n = 0
  · subst n
    have zero (i) : atom (0 : I →₀ ℕ) ((p 0) i) = 0 := by
      rw [h.coeff_zero,z,atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero]
    simp only [homogeneous,zero,zero_mul,sum_const_zero,norm_zero,pow_zero,mul_one]
    positivity
  refine (magnitude (p n) lo).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) u n).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_of_le_one t e q) (pow_nonneg b n)))
    (norm_nonneg _)

/-- Use this only on a fixed local patch. The input dimension enters
the radius here, before any substitution of lattice variables. -/
theorem small_cube (h : ContDiffAt ℝ ω f 0) (z : f 0 = 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ ρ, 0 ≤ ρ → ρ ≤ R → ∃ T, ‖T‖ ≤ ε ∧ Realizes f ρ T := by
  obtain ⟨p,r,t⟩ := h.analyticAt
  obtain ⟨s,sp,ls⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp t.r_pos
  have b : (0:ℝ) < s := by exact_mod_cast sp
  have a := p.summable_norm_mul_pow (ls.trans_le t.r_le)
  let S := ∑' n, ‖p n‖ * (s:ℝ)^n
  have n : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  let c := min 1 (ε/(S+1))
  have pc : 0 < c := lt_min one_pos (by positivity)
  have ec : c ≤ 1 := min_le_left _ _
  have uc : S*c ≤ ε := by
    have j := (le_div_iff₀ (by positivity : 0 < S+1)).mp (min_le_right 1 (ε/(S+1)))
    change c * _ ≤ _ at j
    nlinarith
  refine ⟨s*c/(Fintype.card I+1 : ℝ), by positivity, ?_⟩
  intro ρ hp hs
  have d := (le_div_iff₀ (by positivity : (0:ℝ)<Fintype.card I+1)).mp hs
  have l : (Fintype.card I:ℝ)*ρ ≤ s*c := by nlinarith
  have u : ρ ≤ s := by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have g := small_bound t z hp l b.le pc.le ec
  have y := (a.mul_right c).of_norm_bounded g
  exact ⟨_,(y.hasSum.norm_le_of_bounded (a.hasSum.mul_right c) g).trans uc,
    realizes t hp u ls y.hasSum⟩

end
end YMCS.LocalTaylor
