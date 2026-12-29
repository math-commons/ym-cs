import StripColumns
/-! The bounded-observable alternative needs no four-strip input. A single uniform column-square bound controls the full pair series and its discarded portion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

lemma half_tail (S : Spectrum F) (hd : 0 < d) (p : 0 < t)
    (k : Cluster (weights S z (t/2) t t) d ε) :
    (∑' i, thermal (S.L t t) (t/2) (i+d)) ≤ 48*ε := by
  have w := thermal_list (S.heat _ _ p p) (half_pos p)
  have q (i : ℕ) : thermal (S.L t t) (t/2) i ≤ 3 * weights S z (t/2) t t i := by
    rw [weight_thermal S z _ p p i]
    linarith only [mul_le_mul_of_nonneg_left ((k.1 0).mp hd) (w.nn i)]
  have c := (summable_nat_add_iff d).mpr w.sum
  have e := (summable_nat_add_iff d).mpr (three S z (half_pos p) p p).first.summable
  refine (c.tsum_le_tsum (fun i => q (i+d)) (e.mul_left 3)).trans ?_
  rw [tsum_mul_left]
  linarith only [k.2.2]

lemma Bounded.discarded {Y : MatrixEntries} (b : Bounded Y C)
    (p : 0 < t) (m : 0 < μ) (a : 0 ≤ s) (w : 2*h+s ≤ t/2)
    (hd : 0 < d) (k : Cluster (weights S z (t/2) t t) d ε) :
    Strip.discarded Y (S.L t t) μ h t d s ≤ 48*ε*C := by
  have u := S.heat _ _ p p
  have v := row_series (b.summable u p m a w) d
  have c := (summable_nat_add_iff d).mpr (thermal_list u (half_pos p)).sum
  have g : 0 ≤ C := (tsum_nonneg fun _ => sq_nonneg _).trans (b.2 0)
  refine (v.tsum_le_tsum (fun i => b.row u p m a w (i+d)) (c.mul_right C)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (half_tail S hd p k) g

def UniformColumns (P : ℕ → MatrixEntries) :=
  ∃ C : ℝ, ∀ᶠ n in atTop, Bounded (P n) C

theorem UniformColumns.series (b : UniformColumns P) (l : Tendsto L atTop atTop)
    (S : Spectrum F) (m : 0 < μ) (h : ℝ) : Series S L P μ h := by
  obtain ⟨C,v⟩ := b
  intro s a
  filter_upwards [v,l.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_ge_atTop (2*(2*h+s)))] with n i p k
  exact i.summable (S.heat _ _ p p) p m a (by linarith)

theorem UniformColumns.drops (b : UniformColumns P) (l : Tendsto L atTop atTop)
    (S : Spectrum F) (r : Rates F d z μ) (h : ℝ) : Drops S L P μ h d := by
  obtain ⟨C,v⟩ := b
  intro s a
  have t : Tendsto (fun n => L n / 2) atTop atTop := l.atTop_div_const (by norm_num)
  have u : Tendsto (fun n => -μ*(L n / 2)) atTop atBot :=
    t.const_mul_atTop_of_neg (neg_lt_zero.mpr r.speed)
  have e := (((Real.tendsto_exp_atBot.comp u).const_mul (pref d)).const_mul 48).mul_const C
  simp only [mul_zero,zero_mul] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e ?_ ?_
  · filter_upwards [l.eventually (eventually_gt_atTop 0)] with n p
    exact tsum_nonneg fun i => tsum_nonneg fun j =>
      mul_nonneg (amp_nn (prob_nn (S.heat _ _ p p) p) _) (exp_pos _).le
  filter_upwards [v,l.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_ge_atTop (2*(2*h+s))),
    t.eventually (r.fast.cluster r.live r.uniform S (by norm_num : (1:ℝ) ≤ 2))] with n i p q k
  have f : L n / 2 ∈ Set.Icc (L n / 2) (2*(L n / 2)) := ⟨le_rfl,by linarith⟩
  have j : L n ∈ Set.Icc (L n / 2) (2*(L n / 2)) := ⟨by linarith,by linarith⟩
  exact i.discarded p r.speed a (by linarith : 2*h+s ≤ L n / 2) r.live (k _ f _ j _ j)

end Strip

end Exterior
end YMCS.Five
end
