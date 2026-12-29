import TorusStressThreshold
/-! A single cutoff index suffices for the entire tail. The finite test tolerates empty tails. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

lemma after_of_ratio (h : HeatList f X) (b : unitWeight X d ≤ exp (-μ)) :
    After X d μ := by
  intro j a e
  have m := (div_le_div_of_nonneg_right (h.2.1 a) h.top.le).trans b
  change unitWeight X j ≤ _ at m
  have g := unit_exp h e 1
  rw [rpow_one,mul_one] at g
  rw [g,exp_le_exp] at m
  linarith

lemma After.ratio (b : After X d μ) (h : HeatList f X) :
    unitWeight X d ≤ exp (-μ) := by
  rcases (h.1 d).eq_or_lt with e|e
  · rw [unitWeight,← e,zero_div]
    exact (exp_pos _).le
  have g := unit_exp h e 1
  rw [rpow_one,mul_one] at g
  rw [g,exp_le_exp]
  exact neg_le_neg (b d le_rfl e)

theorem suppression (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (r : 0 < x) (s : 0 < y) (b : After (S.L x y) d μ) (v : t < μ) :
    ∀ᶠ q in cutFilter x y 1, suppressed k d t q := by
  have z := (b.ratio (S.heat _ _ r s)).trans_lt (exp_lt_exp.mpr (neg_lt_neg v))
  filter_upwards [(ratio_unit f S r s d).eventually_lt (threshold_limit x y t) z,
    direct_top f S r s] with q a h
  exact (test_power k d t q h).mpr a.le

theorem suppression_back (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (r : 0 < x) (s : 0 < y) (v : ∃ᶠ q in cutFilter x y 1, suppressed k d μ q) :
    After (S.L x y) d μ := by
  refine after_of_ratio (S.heat _ _ r s) ?_
  by_contra! a
  obtain ⟨q,c,h,b⟩ := (v.and_eventually ((direct_top f S r s).and
    ((threshold_limit x y μ).eventually_lt (ratio_unit f S r s d) a))).exists
  exact b.not_ge ((test_power k d μ q h).mp c)

end YMCS.Marked.Stress
end
