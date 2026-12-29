import StripCutOrder
/-! Extract countably many matrix limits in the same ordered bases. Column norms survive by testing all finite sets. -/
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
variable {P : ℕ → MatrixEntries} {Q : MatrixEntries} {A : ℕ → ℕ → MatrixEntries} {D : ℕ → ℝ}

lemma entry_le (w : Bounded Q C) (i : ℕ × ℕ) : ‖Q i‖^2 ≤ C :=
  ((w.1 i.2).le_tsum i.1 (fun _ _ => sq_nonneg _)).trans (w.2 _)

lemma col_pos (w : Bounded Q C) : 0 ≤ C := (sq_nonneg _).trans (entry_le w (0,0))

lemma column_limit (e : ∀ᶠ i in atTop, Bounded (P i) C)
    (q : Tendsto P atTop (𝓝 Q)) : Bounded Q C := by
  have b (j : ℕ) (s : Finset ℕ) : (∑ k ∈ s, ‖Q (k,j)‖^2) ≤ C := by
    have l : Tendsto (fun i => ∑ k ∈ s, ‖P i (k,j)‖^2) atTop (𝓝 (∑ k ∈ s, ‖Q (k,j)‖^2)) :=
      tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.mp q (k,j)).norm.pow 2
    refine le_of_tendsto l ?_
    filter_upwards [e] with i h
    exact ((h.1 j).sum_le_tsum s (fun _ _ => sq_nonneg _)).trans (h.2 j)
  exact ⟨fun j => summable_of_sum_le (fun _ => sq_nonneg _) (b j),
    fun j => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (b j)⟩

lemma select_one (e : ∀ᶠ i in atTop, Bounded (P i) C) :
    ∃ Q : MatrixEntries, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) := by
  let S : Set MatrixEntries := {T | ∀ j, T j ∈ Metric.closedBall (0:ℂ) (√C)}
  have b : IsCompact S := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have a : ∀ᶠ i in atTop, P i ∈ S := by
    filter_upwards [e] with i k
    intro j
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg _) (col_pos k)).mpr (entry_le k j)
  obtain ⟨Q,_,φ,h,t⟩ := b.tendsto_subseq' a.frequently
  exact ⟨Q,φ,h,t⟩

lemma later_tendsto {Z : Type*} {l : Filter Z} (v : Later φ ψ) (B : ℕ → Z)
    (q : Tendsto (B ∘ ψ) atTop l) : Tendsto (B ∘ φ) atTop l := by
  apply tendsto_def.mpr
  intro s d
  obtain ⟨n,f⟩ := eventually_atTop.mp (q.eventually (eventually_mem_set.mpr d))
  filter_upwards [v n] with k b
  obtain ⟨i,h,e⟩ := b
  change B (φ k) ∈ s
  rw [e]
  exact f i h

theorem select_entries (e : ∀ k, ∀ᶠ i in atTop, Bounded (A k i) (D k)) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
    ∀ k, Tendsto (A k ∘ φ) atTop (𝓝 (Q k)) ∧ Bounded (Q k) (D k) := by
  let U := fun k (φ : ℕ → ℕ) => ∃ Q, Tendsto (A k ∘ φ) atTop (𝓝 Q)
  have step (k : ℕ) (φ : Pick) : ∃ ψ : Pick, U k (φ.val ∘ ψ.val) := by
    obtain ⟨Q,ψ,s,t⟩ := select_one (P := A k ∘ φ.val) (φ.property.tendsto_atTop.eventually (e k))
    exact ⟨⟨ψ,s⟩,Q,t⟩
  obtain ⟨φ,s,v⟩ := refine_all U step
  have q (k : ℕ) : ∃ Q, Tendsto (A k ∘ φ) atTop (𝓝 Q) := by
    obtain ⟨ψ,⟨Q,t⟩,h⟩ := v k
    exact ⟨Q,later_tendsto h (A k) t⟩
  choose Q l using q
  exact ⟨φ,Q,s,fun k => ⟨l k,column_limit (s.tendsto_atTop.eventually (e k)) (l k)⟩⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
