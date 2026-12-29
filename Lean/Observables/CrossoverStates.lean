import CrossoverRead

/-!
# Simultaneous limiting weights at all relative volumes on one refinement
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
open Five.Exterior.Counts
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

variable {D₂ : ℝ}

structure Family (V : Ultrafilter α) (G : α → Mesh 1) (l : ℕ) (T : α → ℕ)
    (d : ℕ) (σ : ℝ) (A : Fin d → ℝ≥0) : Prop where
  scale : Scale (↑V) G T
  domain : Domain l d σ
  list : ListBound A
  tracks : Crossover.Tracks (↑V) G l (Crossover.count G 2) (Crossover.count G 0)
    (Crossover.count G 1) A
  limits : ∀ H z, Peer (↑V) G H T z → 0 < z ∧
    Tendsto (fun i => bulkWeight l (H i)) (↑V) (𝓝 (curve A z))

structure Spot (V : Ultrafilter α) (G : α → Mesh 1) (T : α → ℕ)
    (h : Model l r n F ψ R₀) (z : ℝ) (q : Fin n → ℝ) : Prop where
  prob : Probability q
  attained : ∃ H, Together (↑V) G H T z ∧
    Choice.Converges (↑V) (regulator l H) (mixture h.S q)

def Profiled (V : Ultrafilter α) (G : α → Mesh 1) (T : α → ℕ)
    (h : Model l r n F ψ R₀) (A : Fin d₀ → ℝ≥0) (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ c, (∀ x ∈ bases A, 0 ≤ c x) ∧ ∀ z q, Spot V G T h z q →
    curve A z * u q = series (bases A) c z

lemma Family.build (a : Scale (↑V₀) G T₀) (p : Domain l d₀ σ) :
    ∃ A, Family V₀ G l T₀ d₀ σ A := by
  obtain ⟨A,e,t,y⟩ := a.profile p
  exact ⟨A,a,p,e,t,y⟩

lemma Family.grows (a : Family V₀ G l T₀ d₀ σ A₀) (b : Peer (↑V₀) G H₁ T₀ C₀) :
    Growing (↑V₀) H₁ := by
  obtain ⟨_,w,_⟩ := b.1.window a.domain
  exact w.growing

lemma Family.first (a : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀) :
    ∃ q, Spot V₀ G T₀ h 1 q := by
  obtain ⟨q,b,y⟩ := Periodic.lattice h (a.grows a.scale.self) V₀ le_rfl
  exact ⟨q,b,G,⟨a.scale.self,.of_forall fun _ => rfl⟩,y⟩

#print axioms Family.build
#print axioms Family.grows
#print axioms Family.first

end YMCS.Marked.Corner.Clover
