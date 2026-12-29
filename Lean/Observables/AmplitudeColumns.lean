import AmplitudeUnique

/-!
# Conservation of multiplicity at each surviving positive base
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

structure Amplitudes (V : Ultrafilter α) (G : α → Mesh 1) (T : α → ℕ)
    (h : Model l r n F ψ R₀) (A : Fin d₀ → ℝ≥0) (c : Fin n → ℝ → ℝ) : Prop where
  nn : ∀ i x, x ∈ bases A → 0 ≤ c i x
  price : ∀ z q, Spot V G T h z q → ∀ i,
    curve A z * q i = series (bases A) (c i) z

lemma Family.table (a : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀) :
    ∃ c, Amplitudes V₀ G T₀ h A₀ c := by
  obtain ⟨c,p,g⟩ := a.amplitudes h
  exact ⟨c,p,g⟩

lemma Amplitudes.columns (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) :
    ∀ x ∈ bases A₀, ∑ i, C₁ i x = (multiplicity A₀ x:ℝ) := by
  have t : Set.EqOn (fun x => ∑ i, C₁ i x)
      (fun x => (multiplicity A₀ x:ℝ)) (bases A₀) := by
    refine series_unique (bases_pos _) (fun x e => sum_nonneg fun i _ => b.nn i x e)
      (fun _ _ => Nat.cast_nonneg _) ?_
    intro m g
    obtain ⟨q,p,_⟩ := a.law h (a.scale.longer g)
    rw [← curve_series A₀ (by exact_mod_cast g),series]
    simp_rw [sum_mul]
    rw [sum_comm]
    change ∑ i, series (bases A₀) (C₁ i) m = _
    simp_rw [← b.price _ _ p]
    exact paid_sum p.prob _
  exact fun _ e => t e

lemma Amplitudes.unique (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (b' : Amplitudes V₀ G T₁ h A₀ C₂)
    (a : Family V₀ G l T₀ d₀ σ A₀) (a' : Family V₀ G l T₁ d₀ σ A₀) (i : Fin n) :
    Set.EqOn (C₁ i) (C₂ i) (bases A₀) := by
  refine series_unique (bases_pos _) (b.nn i) (b'.nn i) ?_
  intro m g
  obtain ⟨q,p,v⟩ := a.law h (a.scale.longer g)
  obtain ⟨q',p',v'⟩ := a'.law h (a'.scale.longer g)
  have y := Choice.mixture_injective h.scalar h.theory h.rep h.S
    (show mixture h.S q = mixture h.S q' from
      funext fun x => tendsto_nhds_unique (v x) (v' x))
  rw [← b.price _ _ p,← b'.price _ _ p',y]

#print axioms Family.table
#print axioms Amplitudes.columns
#print axioms Amplitudes.unique

end YMCS.Marked.Corner.Clover
