import FiniteCell

/-!
# Gluing identified responses across the integer partition values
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

variable {q₂ q₃ : Fin n → ℝ} {W₀ : α → Mesh 1}

open Five.Exterior.Counts.Crossover (monoSum monoSum_eq spectrumSet spectrumSet_mem
  spectrumSet_card spectrumSet_eq finite_curve)
variable {A₁ : Fin d₀ → ℝ≥0}

variable {q₄ : Fin n → ℝ} {k₁ : ℕ}

lemma Refinement.closed_cell (a : Refinement V₀ G h d₀ k q)
    (b : Refinement V₁ G₀ h d₀ k₁ q₁) (p : k ≤ t) (f : k₁ ≤ t) (v : t < d₀)
    (u : Matched V₀ G V₁ G₀ h t d₀) :
    Set.EqOn (response V₀ G h) (response V₁ G₀ h) (Set.Icc (t:ℝ) (t+1:ℝ)) := by
  obtain ⟨_,_,x⟩ := a.sweep p v
  obtain ⟨_,_,y⟩ := b.sweep f v
  have e := x.identify y u
  intro Z w
  have l : (𝓝[Set.Ioo (t:ℝ) (t+1:ℝ)] Z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by linarith : (t:ℝ) ≠ t+1)]
    exact w
  have r : (t:ℝ)+1 ≤ d₀ := by exact_mod_cast Nat.succ_le_of_lt v
  have s := Set.Icc_subset_Icc (Nat.cast_le.mpr p) r
  have j := Set.Icc_subset_Icc (Nat.cast_le.mpr f) r
  exact tendsto_nhds_unique_of_eventuallyEq
    ((a.continuous Z (s w)).mono (Set.Ioo_subset_Icc_self.trans s))
    ((b.continuous Z (j w)).mono (Set.Ioo_subset_Icc_self.trans j))
    (eventually_mem_nhdsWithin.mono fun _ g => e g)

theorem Refinement.identify (a : Refinement V₀ G h d₀ k q)
    (b : Refinement V₁ G₀ h d₀ k₁ q₁)
    (u : ∀ t, k ≤ t → k₁ ≤ t → t < d₀ → Matched V₀ G V₁ G₀ h t d₀) :
    Set.EqOn (response V₀ G h) (response V₁ G₀ h) (Set.Icc ((max k k₁:ℕ):ℝ) d₀) := by
  intro Z v
  rw [Set.mem_Icc,Nat.cast_max,max_le_iff] at v
  obtain ⟨⟨p,f⟩,e⟩ := v
  rcases e.eq_or_lt with w|w
  · subst Z
    rw [(a.corners (Nat.cast_le.mp p)).2.respond,(b.corners (Nat.cast_le.mp f)).2.respond]
  have z := (Nat.cast_nonneg k).trans p
  have r := (Nat.floor_lt z).mpr w
  have g := Nat.le_floor p
  have j := Nat.le_floor f
  exact a.closed_cell b g j r (u _ g j r) ⟨Nat.floor_le z,(Nat.lt_floor_add_one Z).le⟩

#print axioms Refinement.closed_cell
#print axioms Refinement.identify

end YMCS.Marked.Corner.Clover
