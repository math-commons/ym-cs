import DominanceInterpolate

/-!
# Lift endpoint criteria from cluster points to the original filter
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

theorem Window.at_upper (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (h : Model l r n F ψ R₀)
    (z : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 (d₀:ℝ))) :
    Choice.Converges φ (regulator l G) (Choice.mean l) := by
  intro x
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,_,_,_,_,_,_,g⟩ := window_passage w p h v
  have e := g.upper (tendsto_nhds_unique g.partition (z.mono_left v))
  rw [(Choice.reference h.scalar h.theory h.rep h.S).2,← e]
  exact g.during x

theorem Window.at_lower (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (h : Model l r n F ψ R₀) (a : FixedRank φ G l k)
    (z : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 (k:ℝ))) (x : StateWord) :
    Tendsto (fun i => regulator l G i x - firstVolume l G i x) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨j,_,_,_,_,_,_,g⟩ := window_passage w p h v
  have e := g.fixed.unique (a.filter_mono v)
  subst j
  have t := g.lower (tendsto_nhds_unique g.partition (z.mono_left v))
  simpa only [t,sub_self] using (g.during x).sub (g.before x)

theorem Window.no_loss (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (h : Model l r n F ψ R₀) (a : FixedRank φ G l d₀) :
    Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 (d₀:ℝ)) ∧
      Choice.Converges φ (regulator l G) (Choice.mean l) := by
  suffices z : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 (d₀:ℝ)) from
    ⟨z,w.at_upper p h z⟩
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨j,_,_,_,_,_,_,g⟩ := window_passage w p h v
  have e := g.fixed.unique (a.filter_mono v)
  subst j
  rw [← g.same.1]
  exact g.partition

#print axioms Window.at_upper
#print axioms Window.at_lower
#print axioms Window.no_loss

end YMCS.Marked.Corner.Clover
