import StripCutWordOSCenter
/-! Directional spectral exclusion implies exact exponential contraction on every centered generator. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}
variable {m : ℝ} {V : Mixed.Table}

lemma diagonal_decay (q : Spectral A.data (2*m)) (v : AtInfinity A.data V)
    (i : ℕ) (p : 0 < b) (u : 0 ≤ s) :
    (remainder A.data V (b+s) i i).re ≤ exp (-s*m) * (remainder A.data V b i i).re := by
  obtain ⟨ρ,e⟩ := q {i} (fun _ => 1)
  have d (t : ℝ) (h : 0 < t) : (remainder A.data V t i i).re =
      transform ρ t - (ρ : Measure ℝ).real {0} := by
    have k := sub_form (A.data t) V {i} (fun _ => 1)
    rw [e.value _ h,e.atom v] at k
    simpa [remainder,form] using congrArg Complex.re k
  rw [d _ (add_pos_of_pos_of_nonneg p u),d _ p]
  simpa only [show 2*m/2=m by ring] using decay_real e.laplace e.gap p.le u

theorem generator_decay (q : Spectral A.data (2*m)) (x : Point A) (s : ℝ≥0) :
    ‖T s (center (state x))‖ ≤ exp (-(s:ℝ)*m) * ‖center (state x)‖ := by
  obtain ⟨V,v,_⟩ := q.vacuum
  have a := center_energy v x 0
  simp only [T_zero,NNReal.coe_zero,add_zero] at a
  refine le_of_sq_le_sq ?_ (mul_nonneg (exp_pos _).le (norm_nonneg _))
  rw [center_energy v,mul_pow,a,pow_two,← exp_add,
    show -(s:ℝ)*m + -(s:ℝ)*m = -((s:ℝ)+s)*m by ring]
  exact diagonal_decay q v _ (add_pos x.pos x.pos) (add_nonneg s.property s.property)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
