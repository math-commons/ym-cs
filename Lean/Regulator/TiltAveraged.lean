import TiltScale
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {S : Set X}
  {P Q : X → ℂ} {o : X} {u v ξ : ℂ} {ε c K : ℝ} {d : ℕ}
open MeasureTheory Gibbs
variable [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {f h : X → ℝ}

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
  {σ : Measure Y} {G : Y → ℂ}
  {L H : ℂ → ℂ} {rep : X → Y}

variable {A B r : ℝ}


/-- The normalized conclusion keeps the actual output logarithm. -/
theorem average_integral (win : Window ν S) (s : IsPreconnected S)
    (b : 0 < d) (z : Continuous rep)
    (p : LogDisk ν P H A) (q : LogDisk σ G L B)
    (o₀ : o ∈ S) (m₀ : P o = 0) (n₀ : G (rep o) = 0) (nz : u ≠ 0)
    (a : Diagonal ν σ rep d G (K*Real.exp (-(8*r))))
    {W : ↥S → ℂ} (cw : Continuous W) (bw : ∀ x, ‖W x‖ ≤ K*Real.exp (-(8*r)))
    (raw : ∀ x : S, (u*exp (P x))^d = v*exp (G (rep x)) * ξ * exp (W x))
    (scale : 4 ≤ r) (vol : 0 < K) (t : d*A + B ≤ K*Real.exp r) :
    let y := W ⟨o,o₀⟩ + ((d:ℂ)*H I - L I)
    ‖y‖ ≤ K*Real.exp (-r) ∧
      (u*(∫ x, exp (P x) ∂ν))^d = v*(∫ y, exp (G y) ∂σ) * ξ * exp y := by
  obtain ⟨y,h⟩ := logged (Q := G ∘ rep) s o₀ p.cont (q.cont.comp z) m₀ n₀ nz cw bw raw
  have u₀ := averaged win b z p q a h scale vol t
  refine ⟨(norm_add_le ..).trans ((add_le_add (bw _) u₀).trans ?_),?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (reserve scale) vol.le
  rw [← p.read,← q.read,mul_pow,← exp_nat_mul,y,exp_add,exp_sub]
  field_simp

end TiltDisk
end YMCS.SignedCover
end
