import DominanceSandwich

/-!
# Sharp bounds on intermediate partition weights and both equality cases
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}
variable {z : ℂ}
variable {V₀ : Ultrafilter α} {φ₀ : Filter α}
open scoped ComplexOrder

open InfiniteBox.Choice (sumAt Converges reflection)
open InfiniteBox.Quantized (rows)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ} {χ : StateWord → ℂ}
variable {Z : α → Fin m → Axis → ℤ}

open InfiniteBox.Choice (RepresentsLaw tests density density_own read_row row_tends Probability mixture)
variable {D₀ : E →ₗ[ℂ] ℂ} {S : Sectors F ψ R₀ n}

open Dominance (oct Squared Enough)
open Freeze (Supported With law)
open Five.Exterior.Counts (Thermodynamic Ready)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Periodic (frozenValue firstVolume)
open Selected (Model)
variable {k t k₀ : ℕ} {σ μ M : ℝ} {q : Fin n → ℝ}
variable {h : Model l r n F ψ R₀}

open InfiniteBox.Frozen (FixedRank)
variable {d₀ : ℕ}

variable {p₀ : Fin n} {X₀ : E}

open Periodic (expandAt tiled regulator tile_grows)

open Dominance (stretchCost Frame)
open Five.Exterior.Counts (stretch toll)
variable {L₀ U₀ : α → ℕ} {ρ : ℝ} {q₁ : Fin n → ℝ}

variable {H₀ : ℝ}

variable {D₁ : ℝ}

variable {z₀ z₁ : ℂ}

lemma paid_sum (b : Probability q) (C : ℝ) : ∑ i, C*q i = C := by
  rw [← Finset.mul_sum,b.2,mul_one]

theorem Passage.range (g : Passage φ G h d₀ k D₁ q q₁) :
    (k:ℝ) ≤ D₁ ∧ D₁ ≤ d₀ := by
  have b := (Choice.reference h.scalar h.theory h.rep h.S).1
  constructor
  · simpa only [paid_sum g.first,paid_sum g.second] using
      Finset.sum_le_sum fun i (_ : i ∈ univ) => (g.bounds i).1
  · simpa only [paid_sum g.second,paid_sum b] using
      Finset.sum_le_sum fun i (_ : i ∈ univ) => (g.bounds i).2

theorem Passage.lower (g : Passage φ G h d₀ k D₁ q q₁) (e : D₁ = k) : q₁ = q := by
  haveI := g.live
  obtain ⟨_,_,w⟩ := g.fixed.exists
  have a (i) (_ : i ∈ univ) : q i ≤ q₁ i := by
    have b := (g.bounds i).1
    rw [e] at b
    exact le_of_mul_le_mul_left b (by exact_mod_cast w.rank : 0 < (k:ℝ))
  exact (funext fun i => (sum_eq_sum_iff_of_le a).mp
    (g.first.2.trans g.second.2.symm) i (mem_univ _)).symm

theorem Passage.upper (g : Passage φ G h d₀ k D₁ q q₁) (e : D₁ = d₀) :
    q₁ = h.S.weight := by
  have y := (Choice.reference h.scalar h.theory h.rep h.S).1
  obtain ⟨_,_,_,_,w⟩ := g.window
  have a (i) (_ : i ∈ univ) : q₁ i ≤ h.S.weight i := by
    have b := (g.bounds i).2
    rw [e] at b
    exact le_of_mul_le_mul_left b (by exact_mod_cast w.rank : 0 < (d₀:ℝ))
  exact funext fun i => (sum_eq_sum_iff_of_le a).mp
    (g.second.2.trans y.2.symm) i (mem_univ _)

theorem Passage.same (g : Passage φ G h d₀ d₀ D₁ q q₁) :
    D₁ = d₀ ∧ q₁ = h.S.weight ∧ q = h.S.weight := by
  have e := le_antisymm g.range.2 g.range.1
  exact ⟨e,g.upper e,(g.lower e).symm.trans (g.upper e)⟩

#print axioms paid_sum
#print axioms Passage.range
#print axioms Passage.lower
#print axioms Passage.upper
#print axioms Passage.same

end YMCS.Marked.Corner.Clover
