import StripSpectrum
/-! Use separations s and 2s to rule out a purely ultraviolet signal. A contact term at time zero cancels. -/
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

variable {A W : ℕ × ℕ → ℝ} {E : ℕ → ℝ} {α B : ℝ}

lemma damped (p : 0 ≤ x) : x - 2*x^2 ≤ exp (-x) - exp (-(2*x)) := by
  linarith only [one_sub_le_exp_neg x,quadratic_upper (by positivity : 0 ≤ 2*x)]

lemma Moment.separated (w : Moment A E α B) (a : ∀ i, 0 ≤ A i)
    (u : Summable A) (e : ∀ i, 0 ≤ E i) (p : 0 ≤ s) :
    s*α - 2*s^2*B ≤ (∑' i, frozen A E s i) - (∑' i, frozen A E (2*s) i) := by
  obtain ⟨W,x,y,f,g,i,j,h,v⟩ := w.witness
  have z := (frozen_series a u e p).hasSum.sub
    (frozen_series a u e (show 0 ≤ 2*s by positivity)).hasSum
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h p)
      (mul_le_mul_of_nonneg_left v (show 0 ≤ 2*s^2 by positivity))).trans ?_
  refine hasSum_le ?_ ((i.mul_left s).sub (j.mul_left (2*s^2))) z
  intro k
  have m := mul_nonneg p (e k.2)
  have b := sub_nonneg.mpr (exp_le_exp.mpr (show -(2*(s*E k.2)) ≤ -(s*E k.2) by linarith))
  simp only [first,second,frozen]
  rw [show -s*E k.2 = -(s*E k.2) by ring,show -(2*s)*E k.2 = -(2*(s*E k.2)) by ring]
  linarith only [mul_le_mul_of_nonneg_left (damped m) (f k),mul_le_mul_of_nonneg_right (g k) b]

variable {U : ℕ → ℕ × ℕ → ℝ} {Y : ℕ → ℕ → ℝ} {d : ℕ} {D : ℕ → ℝ}
  {G V : ℕ → ℝ → ℝ} {m : ℝ} {g : ℝ → ℝ}

theorem Transfer.frozen_limit (t : Transfer U Y d D m G V g)
    (e : ∀ᶠ n in atTop, ∀ i, 0 ≤ Y n i) (p : 0 ≤ s) :
    Tendsto (fun n => ∑' i, frozen (U n) (Y n) s i) atTop (𝓝 (g s)) := by
  have l := ((t.limit s p).sub (t.discard s p)).div
    (t.shrink.const_mul s).rexp (exp_pos _).ne'
  simp only [sub_zero,mul_zero,exp_zero,div_one] at l
  have k : ∀ᶠ n in atTop,
      (G n s - V n s)/exp (s*D n) ≤ ∑' i, frozen (U n) (Y n) s i ∧
      (∑' i, frozen (U n) (Y n) s i) ≤ G n s := by
    filter_upwards [e,t.nn,t.split,t.series 0 le_rfl,t.series s p,t.initial s p]
      with n a b c i j v
    rw [show term (U n) (Y n) 0 = U n by funext i; simp [term]] at i
    obtain ⟨r,z⟩ := compare_series b a c.2 p (frozen_series b i.summable a p).hasSum j v
    exact ⟨(div_le_iff₀ (exp_pos _)).mpr (by linarith only [z]),r⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l (t.limit s p)
    (k.mono fun _ a => a.1) (k.mono fun _ a => a.2)

theorem Transfer.separated (t : Transfer U Y d D m G V g)
    (e : ∀ᶠ n in atTop, ∀ i, 0 ≤ Y n i)
    (w : ∀ᶠ n in atTop, Moment (U n) (Y n) α B) (p : 0 ≤ s) :
    s*α - 2*s^2*B ≤ g s - g (2*s) := by
  refine ge_of_tendsto ((t.frozen_limit e p).sub
    (t.frozen_limit e (by positivity : 0 ≤ 2*s))) ?_
  filter_upwards [w,e,t.nn,t.series 0 le_rfl] with n h a b u
  rw [show term (U n) (Y n) 0 = U n by funext i; simp [term]] at u
  exact h.separated b u.summable a p

end Strip

end Exterior
end YMCS.Five
end
