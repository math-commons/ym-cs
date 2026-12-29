import StationaryForce

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)

variable (W : Form (bare l M τ (normalizedAction β A) 1 1))


variable {m K α : ℝ} (d : Decay m K α) (w : Controls m K W)

include d old ht w in
theorem force_bound (v : Space M) :
    ‖W.op (response B v)‖^2 ≤ K * (4 * angular (vel v) / τ) := by
  have q (x) := And.intro ((mul_nonneg d.p.le (sq_nonneg _)).trans (w x).1) (w x).2
  exact (Bound.energy_norm W.symm d.k q _).trans
    (mul_le_mul_of_nonneg_left (response_energy B old ht W v) d.k.le)

structure LocalForce (B : Branch l M β τ A)
    (W : Form (bare l M τ (normalizedAction β A) 1 1)) (m K : ℝ) : Prop where
  derivative : ContDiffAt ℝ ω (selected B) 0
  control : Controls m K W
  response_size : ∀ v, m * ‖response B v‖^2 ≤ 4 * angular (vel v) / τ
  force_size : ∀ v, ‖W.op (response B v)‖^2 ≤ K * (4 * angular (vel v) / τ)
  support : ∀ x v, focused v x → ∀ j, 13 < dist (anchor l M j) (corner l M x) →
    W.op (response B v) j = 0

/-- Uniform control of the actual stationary derivative and of the
locality of its right hand side, also for nonlocal incoming actions. -/
theorem uniform_force (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ m K α : ℝ, Decay m K α ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A → ∀ (B : Branch l M β τ A),
      ∃ W : Form (bare l M τ (normalizedAction β A) 1 1), LocalForce B W m K := by
  obtain ⟨m,K,p,k,c⟩ := controlled_near l ht
  obtain ⟨α,d⟩ := decay_exists p k
  refine ⟨m,K,α,d,?_⟩
  intro M β C A a B
  obtain ⟨o,t,h,_⟩ := data a
  have z := (c a B).self_of_nhds
  rw [Controlled,center_one] at z
  obtain ⟨W,w⟩ := z
  exact ⟨W,(stationary_branch B t o ht h).1,w,response_norm B a ht W w,
    force_bound B a ht W d w,fun _ _ g => force_local B a ht W g⟩


end
end YMCS.Torus.Vacuum.Slice
