import BlockDifference

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {s A ε K₀ L K C d ρ : ℝ} {h : ℕ}

def exposure (A : ℝ) (h : ℕ) := (A+2)^h

structure Window (s A ε K₀ L K C d : ℝ) (h : ℕ) : Prop where
  size : 0 < h
  propagation : 0 ≤ A
  drift : 0 ≤ ε
  initial : 0 ≤ K₀
  fresh : 0 ≤ L
  cost : 0 ≤ C
  budget : 4 * exposure A h * (K₀ + (L+1)) ≤ K
  small : exposure A h * (A*ε) ≤ 1/4
  shrink : charge s C * d ≤ 1/2

lemma exposure_one (ha : 0 ≤ A) (h : ℕ) : 1 ≤ exposure A h :=
  one_le_pow₀ (by linarith : 1 ≤ A+2)

variable (u : Window s A ε K₀ L K C d h)
include u
lemma Window.start : K₀ ≤ K := by
  have e := exposure_one u.propagation h
  have b := u.budget
  nlinarith [u.initial,u.fresh,mul_nonneg (sub_nonneg.mpr e)
    (add_nonneg u.initial (add_nonneg u.fresh zero_le_one))]

lemma Window.slack {m : ℕ} (g : m ≤ h) :
    (A+2)^m * (K₀ + (A*ε*K + (L+1))) ≤ K / 2 := by
  have a := u.propagation
  have b := u.drift
  have lo := u.initial
  have f := u.fresh
  have k := lo.trans u.start
  have e : (A+2)^m ≤ exposure A h := pow_le_pow_right₀ (by linarith) g
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  linarith only [u.budget,mul_le_mul_of_nonneg_right u.small k]

omit u in
theorem window_choice (s : ℝ) (ha : 0 ≤ A) (h0 : 0 ≤ K₀) (hL : 0 ≤ L)
    (hc : 0 ≤ C) (d : ℕ → ℝ) (t : Filter.Tendsto d Filter.atTop (nhds 0)) :
    ∃ h K η, 0 < η ∧ ∀ ε, 0 ≤ ε → ε ≤ η → Window s A ε K₀ L K C (d h) h := by
  have p : ∀ᶠ n in Filter.atTop, charge s C * d n < 1/2 :=
    (t.const_mul (charge s C)).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n,hn,he⟩ := (p.and (Filter.eventually_gt_atTop 0)).exists
  have en := exposure_one ha n
  let η := 1/(4*(exposure A n*A+1))
  have hpos : 0 < 4*(exposure A n*A+1) := by have := (zero_le_one.trans en : 0 ≤ exposure A n); positivity
  refine ⟨n,4*exposure A n*(K₀+(L+1)),η,div_pos one_pos hpos,fun ε hp le =>
    ⟨he,ha,hp,h0,hL,hc,le_rfl,?_,hn.le⟩⟩
  have w := (le_div_iff₀ hpos).mp le
  linarith


end
end YMCS.AnalyticHistory
