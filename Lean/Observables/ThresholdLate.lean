import ThresholdStart

/-!
# A cofinal schedule of last crossings between the two ranks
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

open Five.Exterior.Counts.Crossover (Scale Peer ListBound curve bases series BoundedOn
  innerLength markAt Probe)
open Five.Exterior.Counts hiding series
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

variable {D₂ : ℝ}

variable {ι : Type} {η : Filter ι} {V₁ : Ultrafilter ι}
variable {c₁ : ι → ℝ → ℝ} {c₂ : ℝ → ℝ}
variable {u₁ : ι → (Fin n → ℝ) → ℝ} {u₂ : (Fin n → ℝ) → ℝ}

variable {O' : α → Observation 1 m}

variable {D₃ : α → Period} {η₀ : α → Filter ι} {G₀ : ι → Mesh 1}
open Five.Exterior.LimitRank (Fast pref)

variable {P₁ : Period → ℝ} {z₃ : ℝ}
open Five.Exterior.Counts (reading)

open Five.Exterior.Counts.Crossover (series_unique curve_series multiplicity longer bases_pos)
variable {C₁ C₂ : Fin n → ℝ → ℝ}

variable {T₁ : α → ℕ}

variable {L₁ U₁ : α → ℕ} {w' : Mesh 1}
variable {m₁ m₂ m₃ m₄ : ℕ}

open Five.Exterior.Counts.Crossover (volumeAt)

variable {x₀ : StateWord}
open Choice (character)

variable {J₀ J₁ : α → ℂ}

open Five.Exterior.Counts.Crossover (Least)

def clocks (l : ℕ) (z : ℝ) (G : α → Mesh 1) (i : α) := lastCube l z (G i)
def cubesAt (G : α → Mesh 1) (T : α → ℕ) (i : α) := cubeAt (G i) (T i)

lemma many_high (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (d : FixedRank φ G l k) (u : (k:ℝ) < C₀) (q : C₀ < d₀) :
    ∀ᶠ i in φ, BddAbove (highCubes l C₀ (G i)) ∧ (highCubes l C₀ (G i)).Nonempty := by
  filter_upwards [d,high_large a v (lt_of_le_of_lt (Nat.cast_nonneg _) u) q 0] with i p b
  obtain ⟨_,w⟩ := p
  obtain ⟨j,e,_⟩ := b
  exact ⟨high_bounded w u,j,e⟩

theorem clock_late (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (d : FixedRank φ G l k) (u : (k:ℝ) < C₀) (q : C₀ < d₀) :
    Tendsto (fun i => (G i).a * clocks l C₀ G i) φ atTop := by
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [many_high a v d u q,high_large a v
    (lt_of_le_of_lt (Nat.cast_nonneg _) u) q R] with i b c
  obtain ⟨j,e,h⟩ := c
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_csSup b.1 e)) (G i).pos.le)

lemma cube_scale (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Tendsto (fun i => (G i).a * T₀ i) φ atTop) :
    Scale φ (cubesAt G T₀) (fun i => T₀ i + 1) := by
  refine ⟨v,tendsto_atTop_mono (fun i => ?_) t,2,.of_forall fun i j => ?_⟩
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) (G i).pos.le
  simp only [cubesAt,cube_side_count,lengthOf,Set.mem_Icc,le_refl,and_self]

lemma cube_volume (w : Mesh 1) (j : ℕ) :
    volumeAt (cubeAt w j) = (lengthOf j:ℝ)^3 := by
  simp only [Crossover.volumeAt,cube_side_count]
  ring

#print axioms many_high
#print axioms clock_late
#print axioms cube_scale
#print axioms cube_volume

end YMCS.Marked.Corner.Clover
