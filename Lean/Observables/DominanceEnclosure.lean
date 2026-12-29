import DominanceCompact

/-!
# Rank weighted inequalities on both sides of the joint limit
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

theorem Batch.Follows.enclose [φ.NeBot] (a : B.Follows φ G Y)
    (w : Window φ G L₀ U₀ (stretch d₀ σ)) (d : FixedRank φ G l k)
    (y₀ : Tendsto (fun i => B.eight.frozen (B.eightSites (Y i)) (G i) l) φ (𝓝 z₀))
    (y₁ : Tendsto (fun i => B.eight.lattice (B.eightSites (Y i)) (G i) l) φ (𝓝 z₁))
    (f : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 D₁))
    (g : Start l d₀ σ H) (u : Enough d₀ (σ*H))
    (b : ∀ i, Inside (B.plan i) (fun _ => H/2))
    (c : ∀ i, Clear (B.eight.plan i) (fun _ => H)) :
    (k:ℝ)*z₀.re ≤ D₁*z₁.re ∧ D₁*z₁.re ≤
      Dominance.price d₀ (σ*H) * ‖B.eight.finite l (fun _ => H)‖ := by
  have e := length_tends w.mesh g.pos σ
  have i := (a.eight_tends w.mesh).cube l w.mesh g.pos c
  have L := ((Complex.continuous_re.tendsto _).comp y₀).const_mul (k:ℝ)
  have M := f.mul ((Complex.continuous_re.tendsto _).comp y₁)
  have U := (((Dominance.price_cont d₀).tendsto _).comp e).mul i.norm
  have R := w.ratio.mul U
  have T := (w.cost g.1 g.2.1).mul (w.ratio.mul M)
  rw [one_mul] at R
  rw [one_mul,one_mul] at T
  refine ⟨le_of_tendsto_of_tendsto L T ?_,le_of_tendsto_of_tendsto M R ?_⟩
  all_goals
    filter_upwards [d,g.begins w.mesh,u.late e,a.room w.mesh (half_pos g.pos) b,
      shorter w.mesh g.pos,w.frame g u,w.fits g.pos,w.sides] with i t j z h v x o m
    obtain ⟨_,k₀⟩ := t
    have y := h.sandwich k₀ j z v x o m
    first | exact y.1 | exact y.2

#print axioms Batch.Follows.enclose

end YMCS.Marked.Corner.Clover
