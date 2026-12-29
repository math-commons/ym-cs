import TiltLift
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {S : Set X}
  {P Q : X → ℂ} {o : X} {u v ξ : ℂ} {ε c K : ℝ} {d : ℕ}

lemma Near.product {η x y : ℂ} (a : Near ξ ε u v) (b : Near η c x y) :
    Near (ξ*η) (ε+c) (u*x) (v*y) := by
  obtain ⟨z,p,f⟩ := a
  obtain ⟨r,q,g⟩ := b
  exact ⟨z+r,(norm_add_le ..).trans (add_le_add p q),by rw [f,g,exp_add]; ring⟩

lemma Near.factor {x y : ℂ} (a : Near ξ ε u v) (b : ‖x-y‖ ≤ c) :
    Near ξ (ε+c) (u*exp x) (v*exp y) := by
  have h : Near 1 c (exp x) (exp y) := by
    refine ⟨x-y,b,?_⟩
    rw [mul_one,← exp_add,add_sub_cancel]
  simpa only [mul_one] using a.product h

lemma Near.modulus (a : Near ξ ε u v) (hz : ‖ξ‖ = 1) (nz : v ≠ 0) :
    |Real.log ‖u‖ - Real.log ‖v‖| ≤ ε := by
  obtain ⟨z,h,e⟩ := a
  rw [e,norm_mul,norm_mul,hz,mul_one,norm_exp,Real.log_mul (norm_ne_zero_iff.mpr nz)
    (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left]
  exact (abs_re_le_norm z).trans h

lemma Near.at_degree (a : Near ξ ε (u^d) v) (hz : ‖ξ‖ = 1) (nz : v ≠ 0) :
    |(d:ℝ)*Real.log ‖u‖ - Real.log ‖v‖| ≤ ε := by
  have b := a.modulus hz nz
  rw [norm_pow,Real.log_pow] at b
  exact b

def tilt (r : ℝ) (z : ℂ) : ℝ := z.re + r*z.im

lemma tilt_bound {r : ℝ} (h : |r| ≤ 4) (u : ℂ) : |tilt r u| ≤ 5*‖u‖ := by
  have k := mul_le_mul h (abs_im_le_norm u) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [k,abs_re_le_norm u]

lemma tilt_scaled (d : ℕ) (r : ℝ) (x y : ℂ) :
    tilt r ((d:ℂ)*x-y) = (d:ℝ)*tilt r x-tilt r y := by
  simp [tilt,mul_re,mul_im]
  ring

theorem packet_change (s : IsPreconnected S) (p : o ∈ S)
    (hp : ContinuousOn P S) (hq : ContinuousOn Q S)
    (z : P o = 0) (w : Q o = 0) (m : 2*ε < 1) (nz : u ≠ 0)
    (g : ∀ x ∈ S, Near ξ ε ((u*exp (P x))^d) (v*exp (Q x))) :
    Near ξ ε (u^d) v ∧ ∀ r : ℝ, |r| ≤ 4 → ∀ x ∈ S,
      |(d:ℝ)*tilt r (P x) - tilt r (Q x)| ≤ 10*ε := by
  have q := lift_packets s p (continuousOn_const.mul hp) hq
    (show (d:ℂ) * P o = 0 by rw [z,mul_zero]) w m (pow_ne_zero d nz)
    (ξ := ξ) (v := v) (by
      intro x hx
      simpa only [Pi.mul_apply,mul_pow,exp_nat_mul] using g x hx)
  refine ⟨q.1,fun r hr x hx => ?_⟩
  rw [← tilt_scaled]
  exact (tilt_bound hr _).trans
    ((mul_le_mul_of_nonneg_left (q.2 x hx) (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring))

end TiltDisk
end YMCS.SignedCover
end
