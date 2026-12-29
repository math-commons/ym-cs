import ThresholdLate

/-!
# Vanishing overshoot at every interior thermal level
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

lemma next_peer (a : Scale φ (cubesAt G T₀) (fun i => T₀ i+1)) :
    Peer φ (cubesAt G T₀) (cubesAt G (fun i => T₀ i+1)) (fun i => T₀ i+1) 1 := by
  refine ⟨⟨a.spacing,a.diverge,4,.of_forall fun i j => ?_⟩,.of_forall fun _ => rfl,?_⟩
  · rw [cubesAt,cube_side_count,lengthOf]
    exact ⟨by omega,by omega⟩
  have t := (a.ticks 2).const_div_atTop 2
  have u := (t.const_add 1).pow 3
  rw [add_zero,one_pow] at u
  refine u.congr fun i => ?_
  rw [cubesAt,cubesAt,cube_side_count,cube_volume,cube_volume,← div_pow]
  have e : (lengthOf (T₀ i):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold lengthOf;omega)
  congr 1
  rw [eq_div_iff e,add_mul,div_mul_cancel₀ _ e,one_mul,lengthOf,lengthOf]
  push_cast
  ring

lemma cube_jump (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Tendsto (fun i => (G i).a * T₀ i) φ atTop) :
    Tendsto (fun i => bulkWeight l (cubeAt (G i) (T₀ i+1)) -
      bulkWeight l (cubeAt (G i) (T₀ i))) φ (𝓝 0) := by
  obtain ⟨_,p⟩ := a.domain
  have y := cube_scale v t
  exact y.matching p (next_peer y)

theorem clock_value (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (d : FixedRank φ G l k) (u : (k:ℝ) < C₀) (q : C₀ < d₀) :
    Tendsto (fun i => bulkWeight l (cubesAt G (clocks l C₀ G) i)) φ (𝓝 C₀) := by
  have g := (cube_jump a v (clock_late a v d u q)).const_sub C₀
  rw [sub_zero] at g
  have b := (many_high a v d u q).mono fun _ p => last_brackets p.1 p.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (b.mono fun _ y => y.1.le) ?_
  filter_upwards [b] with i p
  unfold cubesAt clocks
  linarith only [p.2]

#print axioms next_peer
#print axioms cube_jump
#print axioms clock_value

end YMCS.Marked.Corner.Clover
