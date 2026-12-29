import OrderedSectors

/-!
# Exhausting the relative size cases for arbitrary pairs of bounded aspect schedules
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

def Outgrows (φ : Filter α) (T U : α → ℕ) :=
  ∀ K : ℕ, ∀ᶠ i in φ, K*T i < U i

lemma fits_or_outgrows (V : Ultrafilter α) (T U : α → ℕ) :
    (∃ K : ℕ, ∀ᶠ i in (V:Filter α), U i ≤ K*T i) ∨ Outgrows (↑V) T U := by
  by_cases h : ∃ K : ℕ, ∀ᶠ i in (V:Filter α), U i ≤ K*T i
  · exact Or.inl h
  refine Or.inr fun K => ?_
  have t := not_eventually.mp (show ¬∀ᶠ i in (V:Filter α), U i ≤ K*T i from
    fun e => h ⟨K,e⟩)
  exact (Ultrafilter.frequently_iff_eventually.mp t).mono fun _ y => lt_of_not_ge y

lemma common_scale (a : Scale φ G T₀) (b : Scale φ H₁ T₁)
    (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a)
    (u : ∀ᶠ i in φ, T₀ i ≤ T₁ i) (v : ∀ᶠ i in φ, T₁ i ≤ k*T₀ i) :
    Scale φ H₁ T₀ := by
  obtain ⟨K,t⟩ := b.comparable
  refine ⟨b.spacing,a.diverge.congr' ?_,K*k,?_⟩
  · exact e.mono fun _ j => by dsimp only;rw [j]
  filter_upwards [u,v,t] with i p q y j
  rw [mul_assoc]
  exact ⟨(Nat.mul_le_mul_left _ p).trans (y j).1,(y j).2.trans (Nat.mul_le_mul_left _ q)⟩

theorem relative_cases (a : Scale (↑V₀) G T₀) (b : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a) :
    Outgrows (↑V₀) T₀ T₁ ∨ Outgrows (↑V₀) T₁ T₀ ∨
      ∃ T, ComparableMeshes (↑V₀) G H₁ T := by
  rcases fits_or_outgrows V₀ T₀ T₁ with ⟨_,v⟩|h
  · rcases fits_or_outgrows V₀ T₁ T₀ with ⟨_,w⟩|h
    · apply Or.inr
      apply Or.inr
      rcases (Ultrafilter.eventually_or (f:=V₀)).mp
        (Eventually.of_forall fun i => le_total (T₀ i) (T₁ i)) with y|y
      · exact ⟨_,a,common_scale a b e y v,e⟩
      exact ⟨_,common_scale b a (e.mono fun _ g => g.symm) y w,b,e⟩
    exact .inr (.inl h)
  exact .inl h

#print axioms fits_or_outgrows
#print axioms common_scale
#print axioms relative_cases

end YMCS.Marked.Corner.Clover
