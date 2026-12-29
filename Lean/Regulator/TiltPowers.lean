import TiltPhase
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {f g : X → ℂ} {ξ : ℂ} {ε : ℝ}

lemma Lifted.power (q : Lifted ξ ε f g) (n : ℕ) :
    Lifted (ξ^n) (n*ε) (fun i => f i^n) (fun i => g i^n) := by
  obtain ⟨e,c,p⟩ := q
  refine ⟨fun i => n*e i,continuous_const.mul c,fun i => ?_⟩
  dsimp only
  refine ⟨?_,?_⟩
  · rw [norm_mul,norm_natCast]
    exact mul_le_mul_of_nonneg_left (p i).1 (Nat.cast_nonneg _)
  rw [(p i).2,mul_pow,mul_pow,exp_nat_mul]

lemma Lifted.conjugate (q : Lifted ξ ε f g) :
    Lifted (star ξ) ε (fun i => star (f i)) (fun i => star (g i)) := by
  obtain ⟨e,c,p⟩ := q
  refine ⟨fun i => star (e i),c.star,fun i => ?_⟩
  dsimp only
  refine ⟨by rw [norm_star]; exact (p i).1,?_⟩
  rw [(p i).2,star_mul,star_mul,mul_comm (star (exp _)),mul_comm (star ξ)]
  exact congrArg (fun y : ℂ => star (g i) * star ξ * y) (exp_conj (e i)).symm

lemma Lifted.paired (q : Lifted ξ ε f g) (h : ‖ξ‖ = 1) :
    Lifted 1 (2*ε) (fun i => ((‖f i‖^2:ℝ):ℂ)) (fun i => ((‖g i‖^2:ℝ):ℂ)) := by
  obtain ⟨e,c,p⟩ := q
  refine ⟨fun i => ((2*(e i).re:ℝ):ℂ),
    continuous_ofReal.comp (continuous_const.mul (continuous_re.comp c)),fun i => ?_⟩
  dsimp only
  refine ⟨?_,?_⟩
  · rw [norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (p i).1) (by norm_num)
  rw [(p i).2,norm_mul,norm_mul,h,mul_one,norm_exp,mul_one,mul_pow,← ofReal_exp,
    show 2*(e i).re = (e i).re+(e i).re by ring,Real.exp_add,← sq,ofReal_mul]

end TiltDisk
end YMCS.SignedCover
end
