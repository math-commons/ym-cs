import DominanceEndpoints

/-!
# When a single copy disappears the partition sum determines the sector weights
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

open Frozen (Partition)
variable {m₀ : Fin n → ℕ} {O : α → Observation 1 m} {ξ : Locations m}

theorem Passage.shared (g : Passage φ G h d₀ k D₁ q q₁) (i : Fin n)
    (e : (d₀:ℝ)*h.S.weight i = (k:ℝ)*q i) :
    D₁*q₁ i = (k:ℝ)*q i := le_antisymm ((g.bounds i).2.trans_eq e) (g.bounds i).1

lemma Passage.extra (g : Passage φ G h d₀ k D₁ q q₁) (i : Fin n) :
    D₁*q₁ i - k*q i ≤ D₁-k := by
  have y := single_le_sum (s:=univ) (f:=fun j => D₁*q₁ j - k*q j)
    (fun j _ => sub_nonneg.mpr (g.bounds j).1) (mem_univ i)
  rwa [Finset.sum_sub_distrib,paid_sum g.second,paid_sum g.first] at y

theorem Passage.line (g : Passage φ G h d₀ k D₁ q q₁)
    (s : Scalar l d₀) (b : Partition h.S d₀ m₀) (a : d₀ = k+1) (i : Fin n) :
    D₁*q₁ i = (d₀-D₁)*((k:ℝ)*q i)+(D₁-k)*((d₀:ℝ)*h.S.weight i) := by
  haveI := g.live
  obtain ⟨_,_,_,w,t⟩ := g.window
  obtain ⟨_,_,u⟩ := g.fixed.exists
  obtain ⟨c,y,_,e⟩ := g.fixed.subcounts h w.mesh g.first g.before s b
  have l' : (k:ℝ)*q i = c i := by
    rw [e,mul_div_cancel₀ _ (by exact_mod_cast u.rank.ne' : (k:ℝ) ≠ 0)]
  have r' : (d₀:ℝ)*h.S.weight i = m₀ i := by
    rw [(b.2 i).2,mul_div_cancel₀ _ (by exact_mod_cast t.rank.ne' : (d₀:ℝ) ≠ 0)]
  have one : (d₀:ℝ) = k+1 := by exact_mod_cast a
  by_cases p : c i = m₀ i
  · have v := g.shared i (r'.trans (by rw [l',p]))
    rw [v,l',r',p,one]
    ring
  have v : (c i:ℝ)+1 ≤ m₀ i := by exact_mod_cast (lt_of_le_of_ne (y i) p)
  have w' := single_le_sum (s:=univ) (f:=fun j => (d₀:ℝ)*h.S.weight j - D₁*q₁ j)
    (fun j _ => sub_nonneg.mpr (g.bounds j).2) (mem_univ i)
  rw [Finset.sum_sub_distrib,paid_sum (Choice.reference h.scalar h.theory h.rep h.S).1,
    paid_sum g.second] at w'
  have z := g.extra i
  have t' : (d₀:ℝ)*h.S.weight i = (k:ℝ)*q i + 1 := by linarith
  rw [t',one]
  linarith

#print axioms Passage.shared
#print axioms Passage.extra
#print axioms Passage.line

end YMCS.Marked.Corner.Clover
