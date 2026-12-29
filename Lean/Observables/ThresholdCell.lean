import ThresholdEnds

/-!
# One crossing represents an entire open interval between consecutive ranks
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

def middle (j : ℕ) : ℝ := (j:ℝ) + 1/2

lemma cell_bounds (a : ListBound A₀) (u : 0 < d₀) (j : ℕ)
    (b : curve A₀ 1 = middle j) :
    Crossover.multiplicity A₀ 1 ≤ j ∧ j+1 ≤ activeCount A₀ := by
  have v := curve_bounds a u zero_lt_one
  rw [b,middle,Set.mem_Icc] at v
  constructor
  · by_contra! f
    have w : ((j:ℝ) + 1) ≤ (Crossover.multiplicity A₀ 1:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt f
    linarith only [v.1,w]
  by_contra! f
  have w : (activeCount A₀:ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ f
  linarith only [v.2,w]

theorem TraceArc.cell (a : TraceArc V₀ G h A₀ C₁) (j : ℕ)
    (b : curve A₀ 1 = middle j) (v : D₁ ∈ Set.Ioo (j:ℝ) (j+1:ℝ)) :
    ∃ z : ℝ, 0 < z ∧ curve A₀ z = D₁ ∧
      ∀ i, portion V₀ G h i D₁ = series (bases A₀) (C₁ i) z := by
  obtain ⟨e,f⟩ := cell_bounds a.list a.size j b
  have t : (j:ℝ)+1 ≤ activeCount A₀ := by exact_mod_cast f
  obtain ⟨z,p,y⟩ := curve_covers a.list a.size ((Nat.cast_le.mpr e).trans_lt v.1)
    (v.2.trans_le t)
  exact ⟨z,p,y,y ▸ a.values z p⟩

lemma middle_in (p : k ≤ t) (u : t < d₀) :
    middle t ∈ Set.Ioo (k:ℝ) (d₀:ℝ) := by
  have g : (k:ℝ) ≤ t := by exact_mod_cast p
  have e : (t:ℝ) + 1 ≤ d₀ := by exact_mod_cast Nat.succ_le_of_lt u
  unfold middle
  constructor <;> linarith

theorem Refinement.cell (a : Refinement V₀ G h d₀ k q) (p : k ≤ t) (u : t < d₀) :
    ∃ (A : Fin d₀ → ℝ≥0), ∃ c, TraceArc V₀ G h A c ∧ curve A 1 = middle t ∧
      ∀ Z ∈ Set.Ioo (t:ℝ) (t+1:ℝ), ∃ z : ℝ, 0 < z ∧ curve A z = Z ∧
        ∀ i, portion V₀ G h i Z = series (bases A) (c i) z := by
  obtain ⟨A,c,v,b⟩ := a.arc (Set.Ioo_subset_Icc_self (middle_in p u))
  exact ⟨A,c,v,b,fun _ e => v.cell t b e⟩

#print axioms cell_bounds
#print axioms TraceArc.cell
#print axioms middle_in
#print axioms Refinement.cell

end YMCS.Marked.Corner.Clover
