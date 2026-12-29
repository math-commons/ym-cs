import StripCutWordOSRawTests
/-! Adjoining a unit vector adds a zero step to the list. Both exact tests reduce to the original, unpadded input list. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}
variable {e : ℕ → ℕ} {h' : ℝ} {i : ℕ}

lemma raw_zero (p : ∀ i, 0 < α i) (q : 0 < g) (U : ListWords α R L D)
    (H : ℕ → ℝ) (k : ℤ) (ψ φ : ℕ → ℕ) (n a s : ℕ) :
    rawStep g k (withUnit U) (addZero H) ψ φ 0 n a s = 0 := by
  have v : 0 ≤ Torus.beta g (α (ψ s)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  simp only [rawStep,Words.reading,sampled,measurements,table,alone,withUnit,blank_entry v,sub_self]

lemma drop_head (p : ∀ i, 0 < α i) (q : 0 < g) :
    RawSignal g k (withUnit X₀) (addZero H) ψ φ ↔ RawSignal g k X₀ H ψ φ := by
  constructor
  · rintro ⟨(_|i),δ,u,x⟩
    · obtain ⟨a,h⟩ := x.exists
      obtain ⟨t,v⟩ := h.exists
      rw [raw_zero p q] at v
      exact (u.not_ge v).elim
    exact ⟨i,δ,u,x⟩
  rintro ⟨i,δ,u,x⟩
  exact ⟨i+1,δ,u,x⟩

lemma triples_head (p : ∀ i, 0 < α i) (q : 0 < g) :
    RawTriples g k (withUnit X₀) (addZero H) ψ φ m ↔ RawTriples g k X₀ H ψ φ m := by
  refine ⟨fun v i => v (i+1),?_⟩
  rintro v (_|i) n
  · refine ⟨n,le_rfl,fun ε e => .of_forall fun a => .of_forall fun s => ?_⟩
    rw [raw_zero p q,raw_zero p q,mul_zero,sub_zero]
    exact e
  exact v i n

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
