import ExteriorIteration
/-! A uniform finite-rank spectral window along dyadic tori, with an
explicit bound on the entire tail. No assumptions on level splitting. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

variable {M : ℝ}

def lowBand (X : ℕ → ℝ) (r : ℕ) (t M : ℝ) :=
  (∀ j, r ≤ j → 0 < X j → M ≤ energy X j - energy X 0) ∧
  (∑' j, thermal X t (j+r))^r ≤ (r.factorial:ℝ) * allowance r M t

lemma low_of_value {X : ℕ → ℝ} {f : ℝ → ℝ} (h : HeatList f X)
    (ht : 0 < t) (hr : 0 < r) (b : u (thermal X t) (r+1) ≤ allowance r M t) :
    lowBand X r t M := by
  have a := one_le_pow₀ (cost_one r) (n := 4)
  exact ⟨thermal_gap h ht hr (b.trans (div_le_self (exp_pos _).le a)),
    (tail_factorial (thermal_list h ht) r).trans
      (mul_le_mul_of_nonneg_left b (by positivity))⟩

namespace Spectrum
variable (S : Spectrum F)

theorem rank_ceiling (hr : 0 < r) (ht : 0 < t) (hm : 0 < M)
    (h : S.test r t (allowance r M t)) (n : ℕ)
    (a : x ∈ Set.Icc 1 (2*degree r)) (b : y ∈ Set.Icc 1 (2*degree r)) :
    lowBand (S.L (x*(2^n*t)) (y*(2^n*t))) r (2^n*t) M := by
  have d : 0 < (2:ℝ)^n*t := by positivity
  exact low_of_value (S.heat _ _ (mul_pos (one_pos.trans_le a.1) d)
    (mul_pos (one_pos.trans_le b.1) d)) d hr (S.dyadic hr ht hm h n x a y b)

end Spectrum

def startTest (F : Box) (r : ℕ) (t M : ℝ) :=
  ∀ x ∈ Set.Icc 1 (2*degree r), ∀ y ∈ Set.Icc 1 (2*degree r),
    ∀ X, HeatList (fun s => F s (x*t) (y*t)) X →
      u (thermal X t) (r+1) ≤ allowance r M t

theorem exterior_criterion (w : Trace F) (hr : 0 < r) (ht : 0 < t) (hm : 0 < M)
    (h : startTest F r t M) (n : ℕ)
    (a : x ∈ Set.Icc 1 (2*degree r)) (b : y ∈ Set.Icc 1 (2*degree r))
    {X : ℕ → ℝ} (v : HeatList (fun s => F s (x*(2^n*t)) (y*(2^n*t))) X) :
    lowBand X r (2^n*t) M := by
  obtain ⟨S⟩ := spectra w
  have d : 0 < (2:ℝ)^n*t := by positivity
  have z := S.heat _ _ (mul_pos (one_pos.trans_le a.1) d) (mul_pos (one_pos.trans_le b.1) d)
  have e := v.unique z (Eventually.frequently (Eventually.of_forall fun _ => rfl))
  rw [e]
  refine S.rank_ceiling hr ht hm ?_ n a b
  intro x hx y hy
  exact h _ hx _ hy _ (S.heat _ _ (mul_pos (one_pos.trans_le hx.1) ht)
    (mul_pos (one_pos.trans_le hy.1) ht))

end Exterior
end YMCS.Five
end
