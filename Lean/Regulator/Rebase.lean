import AbsoluteComposition

/-! Absolute Taylor series can be passed directly between scales.
Each monomial pays only for its own slots, and repeated occurrences of
one variable have separate indices in the telescoping product. -/

open Finset Metric
namespace YMCS.AbsoluteComposition
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
open scoped Classical
noncomputable section

variable {X J Y Z : Type*} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
    (p : J → Y) {r : ℝ} (hr : 0 ≤ r) (b : X → Z) {μ : ℝ} (hm : 0 ≤ μ)
    (U : Set Z) (π : Z → Y) (F : Series X) (T : X → Series J)

def here (b : X → Z) (_ : X →₀ ℕ) (z : Σ _ : X, ℕ) := b z.1

omit [Finite Z] [PseudoMetricSpace Z] in
lemma places (m : X →₀ ℕ) :
    base U slots (here b) m = U ∪ b '' (m.support : Set X) := by
  unfold base
  congr 1
  ext y
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.1,(mem_sigma.mp hi).1,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,0⟩,mem_sigma.mpr ⟨hi,mem_range.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩,rfl⟩

lemma paid : HasSum (fun m => Real.exp (μ * diam (base U slots (here b) m)) *
    ‖entry m F‖) (cost (w b hm U) F) := by
  simp_rw [places]
  exact (converges (w b hm U) F).hasSum

include hr hm
theorem reindex {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ μ)
    (hπ : ∀ x y, r * dist (π x) (π y) + c * dist x y ≤ μ * dist x y)
    (ht : ∀ i, cost (w p hr {π (b i)}) (T i) ≤ 1) :
    Summable (block F T) ∧
    Real.exp (c * diam U) * cost (w p hr (π '' U)) (subst F T) ≤ cost (w b hm U) F :=
  substitute p hr π U slots (here b) (fun m => entry m F) (fun _ z => T z.1)
    hπ hc' hc (fun _ i _ => ht i.1) (paid b hm U F)

theorem move (hπ : ∀ x y, r * dist (π x) (π y) ≤ μ * dist x y)
    (ht : ∀ i, cost (w p hr {π (b i)}) (T i) ≤ 1) :
    cost (w p hr (π '' U)) (subst F T) ≤ cost (w b hm U) F := by
  have h : ∀ x y, r * dist (π x) (π y) + 0 * dist x y ≤ μ * dist x y := by
    simpa using hπ
  simpa only [zero_mul,Real.exp_zero,one_mul] using
    (reindex p hr b hm U π F T le_rfl hm h ht).2

theorem vary (S : X → Series J)
    (hπ : ∀ x y, r * dist (π x) (π y) ≤ μ * dist x y)
    {q ε : ℝ} (room : q < 1) (he : 0 ≤ ε)
    (hs : ∀ i, cost (w p hr {π (b i)}) (S i) ≤ q)
    (ht : ∀ i, cost (w p hr {π (b i)}) (T i) ≤ 1)
    (hd : ∀ i, cost (w p hr {π (b i)}) (S i - T i) ≤ ε) :
    cost (w p hr (π '' U)) (subst F S - subst F T) ≤
      cost (w b hm U) F * (ε/(1-q)) :=
  RowSubstitution.variation p hr π U slots (here b) (fun m => entry m F)
    (fun _ z => T z.1) (fun _ z => S z.1)
    hπ hm room he (fun _ i _ => hs i.1) (fun _ i _ => ht i.1) (fun _ i _ => hd i.1)
    (paid b hm U F)

end
end YMCS.AbsoluteComposition
