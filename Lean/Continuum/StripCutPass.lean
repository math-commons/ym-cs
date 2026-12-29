import StripCutNormalize
/-! Every fixed pair of strictly positive outer and inner propagations passes on the same chosen subsequence. -/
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

variable {w : ℕ → ℝ}

theorem Data.normalized_limit (d : Data f W) (g : HeatList f X)
    (e : ∀ᶠ i in atTop, Bounded (P i) C) (z : Tendsto P atTop (𝓝 Q))
    (p : 0 < a) (q : 0 < b) (r : 0 < t)
    (x : Tendsto u atTop (𝓝 a)) (y : Tendsto v atTop (𝓝 b)) (k : Tendsto w atTop (𝓝 t)) :
    Tendsto (fun i => normalized (W i) (P i) (w i) (u i) (v i)) atTop
      (𝓝 (normalized X Q t a b)) := by
  have l := (d.double_limit g e z p q x y).2.2
  have m := (d.trace g r k).2
  have c := tendsto_pi_nhds.mp (d.ordered g) 0
  have j := (c.rpow x (.inr p)).mul (c.rpow y (.inr q))
  have h : traceAt X t = exp (f t) := (g.2.2 t r).tsum_eq
  unfold normalized
  rw [h]
  exact (l.div j (mul_pos (rpow_pos_of_pos g.top _) (rpow_pos_of_pos g.top _)).ne').div
    (m.div (c.rpow k (.inr r)) (rpow_pos_of_pos g.top _).ne')
    (div_pos (exp_pos _) (rpow_pos_of_pos g.top _)).ne'

def Matches (W : ℕ → ℕ → ℝ) (P : ℕ → MatrixEntries) (X : ℕ → ℝ) (Q : MatrixEntries) :=
  ∀ (t h b μ : ℝ), 0 < t → 0 < b → 0 < t-2*h-b →
    ∀ u v w : ℕ → ℝ, Tendsto u atTop (𝓝 (t-2*h-b)) → Tendsto v atTop (𝓝 b) →
    Tendsto w atTop (𝓝 t) →
    (∀ᶠ i in atTop, Summable (pair (W i) (P i) (u i) (v i)) ∧
      Summable (power (W i) (w i)) ∧ 0 < W i 0 ∧ 0 < traceAt (W i) (w i)) ∧
    Tendsto (fun i => normalized (W i) (P i) (w i) (u i) (v i)) atTop
      (𝓝 (∑' j, pairTerms Q X μ h t b j))

theorem Data.matches (d : Data f W) (g : HeatList f X)
    (e : ∀ᶠ i in atTop, Bounded (P i) C) (z : Tendsto P atTop (𝓝 Q)) :
    Matches W P X (reduce X Q) := by
  intro t h b μ p q r u v w x y k
  refine ⟨?_,?_⟩
  · obtain ⟨m,l⟩ := d.trace g p k
    have c := tendsto_pi_nhds.mp (d.ordered g) 0
    filter_upwards [(d.double_limit g e z r q x y).2.1,m,c.eventually (lt_mem_nhds g.top),
      l.eventually (lt_mem_nhds (exp_pos _))] with i h a b f
    exact ⟨h,a,b,f⟩
  rw [← normalized_eq g Q μ r q rfl]
  exact d.normalized_limit g e z r q p x y k

theorem Data.common (d : Data f W) (g : HeatList f X)
    (e : ∀ k, ∀ᶠ i in atTop, Bounded (A k i) (D k)) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
    ∀ k, Bounded (Q k) (D k) ∧ Matches (W ∘ φ) (A k ∘ φ) X (Q k) := by
  obtain ⟨φ,Q,m,z⟩ := select_entries e
  exact ⟨φ,fun k => reduce X (Q k),m,fun k => ⟨reduced_column (z k).2 X,
    (d.restrict m.tendsto_atTop).matches g (m.tendsto_atTop.eventually (e k)) (z k).1⟩⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
