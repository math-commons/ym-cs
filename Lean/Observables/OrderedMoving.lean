import OrderedObservables

/-!
# Comparison of moving clover readings at unrelated physical size scales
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

theorem moving_control (g : Scale φ (fun i => (O i).grid) T₀)
    (w : Scale φ (fun i => (O' i).grid) T₁)
    (e : ∀ᶠ i in φ, (O' i).grid.a = (O i).grid.a)
    (h : Model l r n F ψ R₀)
    (t : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    (t' : Tendsto (fun i => sites (O' i)) φ (𝓝 ξ))
    {p : Fin m → Label} (b : Upper (InfiniteBox.shift ⟨p,ξ⟩ u))
    (d : Diameter h.S ⟨_,_,b⟩ C₀) (ε : ℝ) (v : 0 < ε) :
    ∀ᶠ i in φ, max (bulkWeight l (O i).grid) (bulkWeight l (O' i).grid) *
      ‖Torus.reading 1 l p (O i) - Torus.reading 1 l p (O' i)‖ <
        |bulkWeight l (O i).grid - bulkWeight l (O' i).grid| * C₀ + ε :=
  reading_control g w e (Periodic.joint h (grows_of_scale g) t b)
    (Periodic.joint h (grows_of_scale w) t' b) h d ε v

theorem moving_match (g : Scale φ (fun i => (O i).grid) T₀)
    (w : Scale φ (fun i => (O' i).grid) T₁)
    (e : ∀ᶠ i in φ, (O' i).grid.a = (O i).grid.a)
    (h : Model l r n F ψ R₀)
    (t : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    (t' : Tendsto (fun i => sites (O' i)) φ (𝓝 ξ))
    (j : Function.Injective ξ) (p : Fin m → Label)
    (d : Tendsto (fun i => bulkWeight l (O i).grid - bulkWeight l (O' i).grid) φ (𝓝 0)) :
    Tendsto (fun i => Torus.reading 1 l p (O i) - Torus.reading 1 l p (O' i)) φ (𝓝 0) := by
  obtain ⟨_,b⟩ := Choice.upward (P:=⟨p,ξ⟩) j
  exact reading_match g w e (Periodic.joint h (grows_of_scale g) t b)
    (Periodic.joint h (grows_of_scale w) t' b) h d

#print axioms moving_control
#print axioms moving_match

end YMCS.Marked.Corner.Clover
