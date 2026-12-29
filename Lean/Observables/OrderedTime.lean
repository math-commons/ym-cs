import OrderedCost

/-!
# From distant reflected octets to a comparison on stationary vectors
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

theorem Distant.magnitude (u : Distant φ G H₁ h D₁ D₂ q q₁) (p : B.Positive) :
    D₂*B.four.magnitude h q₁ ≤ D₁*B.four.magnitude h q := by
  have a := B.follows u.grows.1.1
  have g := (a.pair u.grows.1.1 0).pair u.grows.1.1 1
  have y := g.joint p.four h u.small.prob u.grows.1 u.small.hierarchy
  have e : B.four.Follows φ H₁ (fun i => B.fourSites (B.rounded (G i))) := by
    intro i j d
    refine (g i j d).congr' ?_
    filter_upwards [u.spacing] with k x
    rw [x]
  exact u.paid a p y (e.joint p.four h u.large.prob u.grows.2 u.large.hierarchy)

def Weighed (h : Model l r n F ψ R₀) (q q₁ : Fin n → ℝ) (Z W : ℝ) (x : E) :=
  W*‖h.prepare q₁ x‖^2 ≤ Z*‖h.prepare q x‖^2

lemma weighed_limit [φ.NeBot] {A : α → E} {y : E}
    (h : Model l r n F ψ R₀) (p : Tendsto A φ (𝓝 y))
    (u : ∀ᶠ i in φ, Weighed h q q₁ D₁ D₂ (A i)) : Weighed h q q₁ D₁ D₂ y := by
  have L := ((((h.prepare q).continuous.tendsto _).comp p).norm.pow 2).const_mul D₁
  have M := ((((h.prepare q₁).continuous.tendsto _).comp p).norm.pow 2).const_mul D₂
  exact le_of_tendsto_of_tendsto M L u

theorem Distant.four (g : Distant φ G H₁ h D₁ D₂ q q₁) (p : B.Positive) :
    Weighed h q q₁ D₁ D₂ (B.four.part F ψ) := by
  have a := Crossing.horizontal h.scalar h.theory (B.four.vector ψ)
  refine weighed_limit h a (.of_forall fun j => ?_)
  have u := g.magnitude (p.slide (axis_nn 2 (Nat.cast_nonneg j)))
  unfold Batch.magnitude Batch.four at u
  rw [Batch.duo_slide _ (by decide : (0:Axis) ≠ 2),
    Batch.duo_slide _ (by decide : (1:Axis) ≠ 2),Batch.Future.advance p.four h j] at u
  exact u

#print axioms Distant.magnitude
#print axioms weighed_limit
#print axioms Distant.four

end YMCS.Marked.Corner.Clover
