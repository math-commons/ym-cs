import DominanceSchedules

/-!
# Real separated moving locations at the two endpoints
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

theorem Window.upper_moving (w : Window φ (fun i => (O i).grid) L₀ U₀ (stretch d₀ σ))
    (a : Domain l d₀ σ) (h : Model l r n F ψ R₀)
    (z : Tendsto (fun i => bulkWeight l (O i).grid) φ (𝓝 (d₀:ℝ)))
    (b : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (c : Function.Injective ξ)
    (p : Fin m → Label) :
    Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨u,e⟩ := Choice.upward (P:=⟨p,ξ⟩) c
  rw [plane_translate l (P:=⟨p,ξ⟩) c u]
  exact (Periodic.joint h w.growing b e).read (w.at_upper a h z)

theorem Window.lower_moving (w : Window φ (fun i => (O i).grid) L₀ U₀ (stretch d₀ σ))
    (a : Domain l d₀ σ) (h : Model l r n F ψ R₀)
    (f : FixedRank φ (fun i => (O i).grid) l k)
    (z : Tendsto (fun i => bulkWeight l (O i).grid) φ (𝓝 (k:ℝ)))
    (b : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (c : Function.Injective ξ)
    (p : Fin m → Label) :
    Tendsto (fun i => Torus.reading 1 l p (O i) - planeMesh l p ξ (O i)) φ (𝓝 0) := by
  obtain ⟨u,e⟩ := Choice.upward (P:=⟨p,ξ⟩) c
  have y := Periodic.joint h w.growing b e
  have t := Periodic.first_moving h w.mesh b e
  unfold Periodic.Agrees at y t
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right,
    zero_add,sub_zero] using (y.add (w.at_lower a h f z ⟨_,_,e⟩)).sub t

#print axioms Window.upper_moving
#print axioms Window.lower_moving

end YMCS.Marked.Corner.Clover
