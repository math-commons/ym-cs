import StripCutWordOSStrong
/-! Strong convergence at infinite time from positivity and symmetry, without a gap assumption. -/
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

lemma falling (f : Space A) : Antitone fun s => ‖T s f‖^2 := by
  intro s t u
  obtain ⟨r,rfl⟩ := exists_add_of_le u
  change ‖T (s+r) f‖^2 ≤ ‖T s f‖^2
  rw [add_comm,T_add]
  exact pow_le_pow_left₀ (norm_nonneg _) (T_contract _ _) 2

lemma midpoint (s t : ℝ≥0) (f : Space A) :
    ⟪T s f,T t f⟫_ℂ = ⟪T ((s+t)/2) f,T ((s+t)/2) f⟫_ℂ := by
  rw [T_symmetric,T_symmetric ((s+t)/2),← T_add,← T_add,add_halves]

lemma distance_drop (f : Space A) {s t : ℝ≥0} (h : s ≤ t) :
    dist (T s f) (T t f) ^ 2 ≤ ‖T s f‖^2 - ‖T t f‖^2 := by
  rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),midpoint,inner_self_eq_norm_sq]
  have u : (s+t)/2 ≤ t := by
    calc
      _ ≤ (t+t)/2 := by gcongr
      _ = t := by rw [add_div,add_halves]
  have k : ‖T t f‖^2 ≤ ‖T ((s+t)/2) f‖^2 := falling f u
  linarith only [k]

theorem equilibrate (f : Space A) : ∃ g, Tendsto (fun s => T s f) atTop (𝓝 g) := by
  let m := fun s => ‖T s f‖^2
  have p : BddBelow (Set.range m) := ⟨0,by rintro _ ⟨s,rfl⟩; exact sq_nonneg _⟩
  have l : Tendsto m atTop (𝓝 (⨅ s, m s)) := tendsto_atTop_ciInf (falling f) p
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' (fun s => √(m s - ⨅ t, m t)) (fun s t h => ?_) ?_
  · exact le_sqrt_of_sq_le ((distance_drop f h).trans (sub_le_sub_left (ciInf_le p t) _))
  simpa using (l.sub_const (⨅ t, m t)).sqrt

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
