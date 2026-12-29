import OrderedBridge

/-!
# A signed octet inequality across disjoint length intervals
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

lemma Batch.Room.bridge (b : B.Room X s)
    (a : Ready (beta 1 w.a) l d₀ (lengthOf t) (σ*w.a))
    (u : Enough d₀ (σ*w.a*lengthOf t)) (c : s < t)
    (x : Frame (beta 1 w.a) l d₀ m₁ m₂ (σ*w.a))
    (y : Frame (beta 1 w'.a) l d₀ m₃ m₄ (σ*w'.a))
    (i : lengthOf t ≤ m₁) (j : m₂ ≤ m₃)
    (v : ∀ e, number w e ∈ Set.Icc m₁ m₂) (z : ∀ e, number w' e ∈ Set.Icc m₃ m₄)
    (p : w'.a = w.a) (q : w.ref = w'.ref) :
    bulkWeight l w' * (B.eight.lattice (B.eightSites X) w' l).re ≤
      ratioCost w' d₀ m₃ m₄ σ * (upperCost w d₀ m₂ σ * (ratioCost w d₀ m₁ m₂ σ *
        (bulkWeight l w * (B.eight.lattice (B.eightSites X) w l).re))) := by
  have f : s < lengthOf t := by unfold lengthOf;omega
  have m (e : Axis) := f.trans_le (i.trans (v e).1)
  have n (e : Axis) := f.trans_le (i.trans (x.low.trans (j.trans (z e).1)))
  rw [← b.oct_mesh _ _ n,← b.oct_mesh _ _ m,← B.test_same X l p q,ratioCost,p]
  rw [p] at y
  exact bridge_paid a u (Dominance.oct_squared (b.support w l))
    (by unfold lengthOf;omega) x y i j v z

#print axioms Batch.Room.bridge

end YMCS.Marked.Corner.Clover
