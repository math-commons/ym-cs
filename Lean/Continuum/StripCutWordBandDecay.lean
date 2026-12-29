import StripCutWordBandBridge
/-! A common positive rate forces disappearance of every fixed ratio interval strictly between the exponential factor and one. -/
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

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

variable {m₀ l v : ℝ}

lemma late_bound (h : Gap A m₀) (i r : ℕ) :
    step A.data i (r+1) ≤ exp (-m₀)^r * step A.data i 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have z := (spectral_of_gap h).ratio i (r+1)
    rw [show 2*m₀/2=m₀ by ring] at z
    rw [pow_succ',mul_assoc]
    exact z.trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

lemma bend_below (h : Gap A m₀) (a : exp (-m₀) < l) (b : v < 1) (p : 0 < κ)
    (i : ℕ) : ∃ r : ℕ, step A.data i (r+1) - step A.data i (r+2) < l^r*(1-v)^2*κ := by
  have e := (exp_pos _).trans a
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (exp_pos _).le e.le)
    ((div_lt_one e).mpr a)
  have t := z.mul_const (step A.data i 1)
  rw [zero_mul] at t
  have v₀ : 0 < 1-v := sub_pos.mpr b
  have u : 0 < (1-v)^2*κ := by positivity
  obtain ⟨r,f⟩ := (t.eventually (gt_mem_nhds u)).exists
  refine ⟨r,((sub_le_self _ (step_decreases A i (r+1)).1).trans
    (late_bound h i r)).trans_lt ?_⟩
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos e r)] at f
  linarith only [f]

theorem Late.exclude (y : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (h : Gap A m₀) : Exclusion g k U H₀ ψ φ (exp (-m₀)) := by
  intro i l v a b κ p
  obtain ⟨r,e⟩ := bend_below h a b p (ι i)
  exact y.small_of_bend w ((exp_pos _).trans a) b e

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
