import DominanceBatch

/-!
# Compare an octet at infinite volume with a fixed physical reference cube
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

lemma Batch.Room.dominates (b : B.Room X s) (g : Thermodynamic (beta 1 w.a) l k μ)
    (a : Ready (beta 1 w.a) l k₀ (lengthOf t) M) (u : Enough k₀ (M*lengthOf t))
    (c : s < t) :
    (k:ℝ)*(B.eight.frozen (B.eightSites X) w l).re ≤
      Dominance.price k₀ (M*lengthOf t) * ‖B.eight.measure (B.eightSites X) (refShape t) w l‖ := by
  have y := Dominance.estimate a (u.large a.floor) (Dominance.oct_squared (b.support w l))
    (by unfold lengthOf; omega) g
  rw [b.oct_law g,b.oct_box w l a.floor (by unfold lengthOf;omega)] at y
  exact y

lemma length_tends (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (s : 0 < H) (σ : ℝ) :
    Tendsto (fun i => (σ*(G i).a)*lengthOf (Discrete.initial G H i)) φ (𝓝 (σ*H)) := by
  simp only [Five.Exterior.Counts.length_eq,mul_assoc]
  exact (show Tendsto _ _ _ from
    (width_tracks (G:=G) v s : Tendsto (fun i =>
      (G i).a * (Five.Exterior.Slab.AlongTime.Lattice.width (Discrete.initial G H i):ℝ))
      φ (𝓝 H))).const_mul _

lemma shorter (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (s : 0 < H) :
    ∀ᶠ i in φ, Discrete.initial G (H/2) i < Discrete.initial G H i :=
  Stress.ordered (fun i => (G i).pos) (half_tracks v (half_pos s)) (half_tracks v s)
    (by linarith)

omit [Fintype I] in
lemma Batch.Follows.eight_tends (g : B.Follows φ G Y)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    B.eight.Follows φ G (fun i => B.eightSites (Y i)) :=
  ((g.pair v 0).pair v 1).pair v 2

#print axioms Batch.Room.dominates
#print axioms length_tends
#print axioms shorter
#print axioms Batch.Follows.eight_tends

end YMCS.Marked.Corner.Clover
