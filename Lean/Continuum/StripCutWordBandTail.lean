import StripCutWordBandExcitation
/-! A common rate for the neighboring-link readings. Each fixed delay is measured after taking its own volume and mesh thresholds. -/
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

variable {m₀ l : ℝ}

def Decays (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (f : Test) (m : ℝ) :=
  ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ᶠ a in atTop, ∀ᶠ j in atTop,
    readout g k U H ψ φ i r f a j < C*exp (-m)^(2*r)

lemma decay_from_zero (h : Gap A m₀) (i r : ℕ) :
    step A.data i r ≤ exp (-m₀)^r * step A.data i 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have z := (spectral_of_gap h).ratio i r
    rw [show 2*m₀/2=m₀ by ring] at z
    rw [pow_succ',mul_assoc]
    exact z.trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

lemma pick_delay (a : exp (-m₀) < l) (p : 0 < κ) (C : ℝ) :
    ∃ r : ℕ, C*exp (-m₀)^(2*r) < l^(2*r)*κ := by
  have e := (exp_pos _).trans a
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (exp_pos _).le e.le)
    ((div_lt_one e).mpr a)
  have t := (z.comp (show Tendsto (fun r : ℕ => 2*r) atTop atTop from
    tendsto_atTop_mono (f := id) (fun i => show i ≤ 2*i by omega) tendsto_id)).const_mul C
  rw [mul_zero] at t
  obtain ⟨r,f⟩ := (t.eventually (gt_mem_nhds p)).exists
  refine ⟨r,?_⟩
  simp only [Function.comp_apply,div_pow,← mul_div_assoc] at f
  rw [div_lt_iff₀ (pow_pos e _)] at f
  linarith only [f]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
