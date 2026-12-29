import OrderedSizes

/-!
# Reference independence and existence of limiting readouts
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

lemma grows_of_scale (a : Scale φ G T₀) : Growing φ G := by
  obtain ⟨_,c⟩ := a.comparable
  refine ⟨a.spacing,fun j => tendsto_atTop_mono' φ ?_ a.diverge⟩
  filter_upwards [c] with i y
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left _ two_pos).trans (y j).1)) (G i).pos.le

theorem read_scale (a : Scale (↑V₀) G T₀) (h : Model l r n F ψ R₀) :
    ∃ Z q, Reading (↑V₀) G h Z q := by
  obtain ⟨_,_,_,p⟩ := domain h.scalar
  obtain ⟨_,w,_⟩ := a.window p
  obtain ⟨Z,_,v⟩ := w.cluster p (V₀:=V₀) le_rfl
  obtain ⟨q,b,y⟩ := Periodic.lattice h w.growing V₀ le_rfl
  exact ⟨Z,q,b,v,y⟩

lemma Reading.select [φ.NeBot] (a : Reading φ G h D₁ q)
    (b : Converges φ (regulator l G) (mixture h.S q₁)) : q = q₁ :=
  Choice.mixture_injective h.scalar h.theory h.rep h.S
    (funext fun x => tendsto_nhds_unique (a.hierarchy x) (b x))

lemma Reading.center (a : Reading (↑V₀) H₁ h D₂ q₁)
    (b : Scale (↑V₀) G T₀) (c : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a) :
    Scale (↑V₀) (fun i => replaceRef (G i) (H₁ i)) T₁ ∧
    Reading (↑V₀) (fun i => replaceRef (G i) (H₁ i)) h D₂ q₁ := by
  have v : Scale (↑V₀) (fun i => replaceRef (G i) (H₁ i)) T₁ := by
    refine ⟨b.spacing,c.diverge.congr' ?_,c.comparable⟩
    filter_upwards [e] with i y
    simp only [replaceRef,y]
  obtain ⟨_,p,_,_,y⟩ := read_scale v h
  have j := a.select (recentered b.spacing e y)
  refine ⟨v,a.prob,a.partition.congr' ?_,j.symm ▸ y⟩
  filter_upwards [e] with i t
  simp only [bulkWeight,replaceRef,number,t]

#print axioms grows_of_scale
#print axioms read_scale
#print axioms Reading.select
#print axioms Reading.center

end YMCS.Marked.Corner.Clover
