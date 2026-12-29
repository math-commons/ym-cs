import AmplitudeZero

/-!
# A single nonnegative table with fixed row and column totals at all volume ratios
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

structure Allocation (V : Ultrafilter α) (G : α → Mesh 1)
    (h : Model l r n F ψ R₀) (A : Fin d₀ → ℝ≥0) (k : ℕ) (q : Fin n → ℝ)
    (c : Fin n → ℝ → ℝ) : Prop where
  nn : ∀ i x, x ∈ levels A → 0 ≤ c i x
  rows : ∀ i, ∑ x ∈ levels A, c i x = (d₀:ℝ)*h.S.weight i
  columns : ∀ x ∈ levels A, ∑ i, c i x = (multiplicity A x:ℝ)
  kept : ∀ i, (k:ℝ)*q i ≤ c i 1
  accounts : ∀ T, Scale (↑V) G T → Amplitudes V G T h A c

theorem Family.allocate (a : Family V₀ G l T₀ d₀ σ A₀)
    (h : Model l r n F ψ R₀) (d : FixedRank (↑V₀) G l k) (u : Probability q)
    (w : Converges (↑V₀) (firstVolume l G) (mixture h.S q)) :
    ∃ c, Allocation V₀ G h A₀ k q c := by
  obtain ⟨c,b⟩ := a.table h
  refine ⟨fillZero h.S A₀ c,?_,filled_row _ _ _,b.filled_column a,?_,?_⟩
  · intro i x v
    rcases mem_insert.mp v with rfl|p
    · rw [fillZero,if_pos rfl]
      exact sub_nonneg.mpr (b.cap a i)
    rw [filled _ _ _ _ p]
    exact b.nn _ _ p
  · intro i
    rw [filled _ _ _ _ (base_unit a.list a.domain.rank)]
    exact b.permanent a d u w i
  intro T s
  refine ⟨fun i x e => ?_,fun z q p i => ?_⟩
  · rw [filled _ _ _ _ e]
    exact b.nn i x e
  rw [(b.rescale a s).price _ _ p i]
  exact sum_congr rfl fun x e => congrArg (· * x^z) (filled h.S A₀ c i e).symm

theorem Allocation.unique (u : Allocation V₀ G h A₀ k q C₁)
    (v : Allocation V₀ G h A₀ k q C₂) (a : Family V₀ G l T₀ d₀ σ A₀) (i : Fin n) :
    Set.EqOn (C₁ i) (C₂ i) (levels A₀) := by
  have e := (u.accounts _ a.scale).unique (v.accounts _ a.scale) a a i
  intro x p
  rcases mem_insert.mp p with rfl|y
  · have g := (u.rows i).trans (v.rows i).symm
    rw [levels,sum_insert (zero_absent _),sum_insert (zero_absent _),
      sum_congr rfl (show ∀ x ∈ bases A₀, C₁ i x = C₂ i x from fun _ j => e j)] at g
    exact add_right_cancel g
  exact e y

#print axioms Family.allocate
#print axioms Allocation.unique

end YMCS.Marked.Corner.Clover
