import CrossoverCommon

/-!
# Partition matching forces agreement along the original refinement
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

def ComparableMeshes (φ : Filter α) (G H : α → Mesh 1) (T : α → ℕ) :=
  Scale φ G T ∧ Scale φ H T ∧ ∀ᶠ i in φ, (H i).a = (G i).a

lemma ComparableMeshes.peer (a : ComparableMeshes (↑V₀) G H₁ T₀) :
    ∃ z, Peer (↑V₀) G H₁ T₀ z := by
  obtain ⟨_,b⟩ := a.1.ratio a.2.1 2
  obtain ⟨_,c⟩ := a.1.ratio a.2.1 0
  obtain ⟨_,e⟩ := a.1.ratio a.2.1 1
  exact ⟨_,a.2.1,a.2.2,Crossover.ratio_volume b c e⟩

lemma ComparableMeshes.refine {η : Filter α} (a : ComparableMeshes φ G H₁ T₀)
    (v : η ≤ φ) : ComparableMeshes η G H₁ T₀ :=
  ⟨a.1.refine v,a.2.1.refine v,a.2.2.filter_mono v⟩

theorem ComparableMeshes.common (a : ComparableMeshes (↑V₀) G H₁ T₀)
    (h : Model l r n F ψ R₀) (e : Tendsto
      (fun i => bulkWeight l (H₁ i) - bulkWeight l (G i)) (↑V₀) (𝓝 0)) :
    Growing (↑V₀) G ∧ Growing (↑V₀) H₁ ∧ ∃ q, Probability q ∧
      Choice.Converges (↑V₀) (regulator l G) (mixture h.S q) ∧
      Choice.Converges (↑V₀) (regulator l H₁) (mixture h.S q) := by
  obtain ⟨_,_,_,p⟩ := domain h.scalar
  obtain ⟨_,b⟩ := Family.build a.1 p
  obtain ⟨_,w⟩ := a.peer
  exact ⟨b.grows a.1.self,b.grows w,b.compare h w e⟩

theorem ComparableMeshes.hierarchy (a : ComparableMeshes φ G H₁ T₀)
    (h : Model l r n F ψ R₀) (e : Tendsto
      (fun i => bulkWeight l (H₁ i) - bulkWeight l (G i)) φ (𝓝 0)) (x : StateWord) :
    Tendsto (fun i => regulator l H₁ i x - regulator l G i x) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,_,_,_,b,c⟩ := (a.refine v).common h (e.mono_left v)
  simpa only [sub_self] using (c x).sub (b x)

#print axioms ComparableMeshes.peer
#print axioms ComparableMeshes.refine
#print axioms ComparableMeshes.common
#print axioms ComparableMeshes.hierarchy

end YMCS.Marked.Corner.Clover
