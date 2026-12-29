import TiltRound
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

lemma small_packet (a : 4 ≤ r) : 2*Real.exp (-(8*r)) < 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (8*r)]

lemma reserve (a : 4 ≤ r) : Real.exp (-(8*r)) + Real.exp (-(2*r)) ≤ Real.exp (-r) := by
  have u : Real.exp (-(8*r)) ≤ Real.exp (-(2*r)) :=
    Real.exp_le_exp.mpr (by linarith)
  conv_rhs => rw [show -r = r + -(2*r) by ring,Real.exp_add]
  have q : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  linarith only [u,mul_le_mul_of_nonneg_right q (Real.exp_pos (-(2*r))).le]

/-- Actual complex integrals. The estimate uses the separation of
real tilted laws on the cover, together with one-box holomorphic logs.
All errors here are totals on the entire upper box. -/
theorem integrated (win : Window ν S) (s : IsPreconnected S)
    (b : 0 < d) (z : Continuous rep)
    (p : LogDisk ν P H A) (q : LogDisk σ G L B)
    (o₀ : o ∈ S) (m₀ : P o = 0) (n₀ : G (rep o) = 0) (nz : u ≠ 0)
    (a : Diagonal ν σ rep d G (Real.exp (-(8*r))))
    (raw : ∀ x ∈ S, Near ξ (Real.exp (-(8*r))) ((u * exp (P x))^d)
      (v * exp (G (rep x))))
    (scale : 4 ≤ r) (t : d*A + B ≤ Real.exp r) :
    Near ξ (Real.exp (-r))
      ((u*(∫ x, exp (P x) ∂ν))^d) (v*(∫ y, exp (G y) ∂σ)) := by
  obtain ⟨y,h⟩ := packet_change (Q := G ∘ rep) s o₀
    p.cont.continuousOn (q.cont.comp z).continuousOn m₀ n₀ (small_packet scale) nz raw
  have u₀ := high_bound win b z p q a h scale t
  rw [← p.read,← q.read,mul_pow,← exp_nat_mul]
  exact (y.factor u₀).raise (reserve scale)

end TiltDisk
end YMCS.SignedCover
end
