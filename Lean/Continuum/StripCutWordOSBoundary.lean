import StripCutWordOSExcited
/-! The positive-time state has a limit at zero. Only the finite diagonal Laplace measure is used, never a prescribed value of the table at zero. -/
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

def near (A : Law) (i n : ℕ) : Point A := ⟨i,1/((n:ℝ)+1),by positivity⟩

lemma near_zero (A : Law) (i : ℕ) :
    Tendsto (fun n => (near A i n).time) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma diagonal_zero (A : Law) (i : ℕ) : ∃ r : ℝ, ∀ b : ℕ × ℕ → ℝ,
    (∀ n, 0 < b n) → Tendsto b atTop (𝓝 0) →
    Tendsto (fun n => (A.data (b n) i i).re) atTop (𝓝 r) := by
  obtain ⟨ρ,l,u⟩ := diagonal_law A i
  refine ⟨transform ρ 0,fun b p q => ?_⟩
  simp_rw [fun n => u _ (p n)]
  unfold transform
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
  · exact .of_forall fun _ => by fun_prop
  · exact .of_forall fun n => l.domination (p n).le
  · exact integrable_const _
  exact .of_forall fun t => (q.neg.mul_const t).rexp

lemma near_cauchy (A : Law) (i : ℕ) : CauchySeq (fun n => state (near A i n)) := by
  obtain ⟨r,u⟩ := diagonal_zero A i
  let x := fun n : ℕ × ℕ => near A i n.1
  let y := fun n : ℕ × ℕ => near A i n.2
  have a : Tendsto (fun n => (x n).time) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    exact (near_zero A i).comp tendsto_fst
  have b : Tendsto (fun n => (y n).time) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    exact (near_zero A i).comp tendsto_snd
  have h : Tendsto (fun n => ‖state (x n) - state (y n)‖^2) atTop (𝓝 (r-2*r+r)) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),state_energy,correlation]
    exact ((u _ (fun n => add_pos (x n).pos (x n).pos) (by simpa using a.add a)).sub
      ((u _ (fun n => add_pos (x n).pos (y n).pos) (by simpa using a.add b)).const_mul 2)).add
      (u _ (fun n => add_pos (y n).pos (y n).pos) (by simpa using b.add b))
  rw [show r-2*r+r = 0 by ring] at h
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using h.sqrt

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
