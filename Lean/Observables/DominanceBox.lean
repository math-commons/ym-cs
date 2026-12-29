import DominanceFactors

/-!
# Keep the bulk normalized partition weight of the target box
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

def bulkWeight (l : ℕ) (w : Mesh 1) :=
  Real.exp (Five.Exterior.Counts.excessAt (beta 1 w.a) l
    (number w 2) (number w 0) (number w 1))

lemma Batch.Room.oct_mesh (b : B.Room X s) (w : Mesh 1) (l : ℕ)
    (p : ∀ d, s < number w d) :
    Dominance.paid (beta 1 w.a) l (oct s (B.test X w l))
      (number w 0) (number w 1) (number w 2) =
      bulkWeight l w * (B.eight.lattice (B.eightSites X) w l).re := by
  rw [Dominance.paid,atBox,box_eq,Dominance.signed_octet (b.support w l) p,
    Dominance.mirrors,b.on_field,Batch.twice_read,Batch.twice_read,Batch.twice_read,
    Batch.read_eq]
  rfl

theorem Batch.Room.sandwich (b : B.Room X s) (g : Thermodynamic (beta 1 w.a) l k μ)
    (a : Ready (beta 1 w.a) l k₀ (lengthOf t) (σ*w.a))
    (u : Enough k₀ (σ*w.a*lengthOf t)) (c : s < t)
    {m₁ m₂ : ℕ} (e : Frame (beta 1 w.a) l k₀ m₁ m₂ (σ*w.a)) (p : lengthOf t ≤ m₁)
    (j : ∀ d, number w d ∈ Set.Icc m₁ m₂) :
    (k:ℝ)*(B.eight.frozen (B.eightSites X) w l).re ≤
      upperCost w k₀ m₂ σ * (ratioCost w k₀ m₁ m₂ σ *
        (bulkWeight l w * (B.eight.lattice (B.eightSites X) w l).re)) ∧
    bulkWeight l w * (B.eight.lattice (B.eightSites X) w l).re ≤
      ratioCost w k₀ m₁ m₂ σ * (Dominance.price k₀ (σ*w.a*lengthOf t) *
        ‖B.eight.measure (B.eightSites X) (refShape t) w l‖) := by
  have y := e.bounds a (u.large a.floor) (Dominance.oct_squared (b.support w l))
    (by unfold lengthOf;omega) p g (j 0) (j 1) (j 2)
  have m : ∀ d, s < number w d := fun d =>
    lt_of_lt_of_le (show s < lengthOf t by unfold lengthOf;omega) (p.trans (j d).1)
  rw [b.oct_law g,b.oct_mesh w l m,b.oct_box w l a.floor (by unfold lengthOf;omega)] at y
  exact y

#print axioms Batch.Room.oct_mesh
#print axioms Batch.Room.sandwich

end YMCS.Marked.Corner.Clover
