import TiltPacket
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {S : Set X}
  {P Q : X → ℂ} {o : X} {u v ξ : ℂ} {ε c K : ℝ} {d : ℕ}
  {W : ↥S → ℂ}

/-- A continuous choice on the physical high box fixes the period, even
when the total error is much larger than one. -/
theorem logged (s : IsPreconnected S) (p : o ∈ S)
    (hp : Continuous P) (hq : Continuous Q)
    (z : P o = 0) (w : Q o = 0) (nz : u ≠ 0)
    (a : Continuous W) (t : ∀ x, ‖W x‖ ≤ ε)
    (g : ∀ x : S, (u * exp (P x))^d = v * exp (Q x) * ξ * exp (W x)) :
    u^d = v * ξ * exp (W ⟨o,p⟩) ∧ ∀ r : ℝ, |r| ≤ 4 → ∀ x ∈ S,
      |(d:ℝ)*tilt r (P x) - tilt r (Q x)| ≤ 10*ε := by
  let o' : S := ⟨o,p⟩
  have m : u^d = v * ξ * exp (W o') := by
    simpa only [z,w,exp_zero,mul_one] using g ⟨o,p⟩
  let D (x : S) := (d:ℂ)*P x - Q x - (W x - W o')
  have e (x : S) : exp (D x) = 1 := by
    unfold D
    rw [exp_sub,div_eq_one_iff_eq (exp_ne_zero _),exp_sub,
      exp_sub,div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)]
    apply mul_left_cancel₀ (pow_ne_zero d nz)
    rw [← mul_assoc,exp_nat_mul,← mul_pow,g,m]
    ring
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp s
  have con : Continuous D :=
    ((continuous_const.mul (hp.comp continuous_subtype_val)).sub
      (hq.comp continuous_subtype_val)).sub (a.sub continuous_const)
  have l := lift_small isPreconnected_univ con.continuousOn (mem_univ o')
    (show D o' = 0 by simp [D,o',z,w]) zero_lt_one
    (fun x _ => ⟨0,norm_zero.le,(e x).trans exp_zero.symm⟩)
  refine ⟨m,fun r hr x hx => ?_⟩
  let y : S := ⟨x,hx⟩
  have j : (d:ℂ)*P x - Q x = W y - W o' :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (l y (mem_univ _)))
  rw [← tilt_scaled,j]
  refine (tilt_bound hr _).trans ?_
  linarith only [t y,t o',norm_sub_le (W y) (W o')]

end TiltDisk
end YMCS.SignedCover
end
