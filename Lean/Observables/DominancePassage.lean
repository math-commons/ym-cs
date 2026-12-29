import DominanceEnclosure

/-!
# Compare the same reflected array under three orders of limits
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

structure Passage (φ : Filter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (d k : ℕ) (Z : ℝ) (q p : Fin n → ℝ) : Prop where
  live : φ.NeBot
  window : ∃ L U σ, Window φ G L U (stretch d σ) ∧ Domain l d σ
  fixed : FixedRank φ G l k
  partition : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 Z)
  first : Probability q
  second : Probability p
  before : Choice.Converges φ (firstVolume l G) (mixture h.S q)
  during : Choice.Converges φ (Periodic.regulator l G) (mixture h.S p)

theorem Passage.reflect (b : Passage φ G h d₀ k D₁ q q₁) (a : B.Follows φ G Y)
    (y₀ : Tendsto (fun i => B.eight.frozen (B.eightSites (Y i)) (G i) l) φ (𝓝 z₀))
    (y₁ : Tendsto (fun i => B.eight.lattice (B.eightSites (Y i)) (G i) l) φ (𝓝 z₁))
    (p : B.Positive) :
    (k:ℝ)*z₀.re ≤ D₁*z₁.re ∧ D₁*z₁.re ≤ (d₀:ℝ)*‖B.eight.limit l‖ := by
  haveI := b.live
  obtain ⟨_,_,σ,w,g⟩ := b.window
  have m := Cylinder.length_top
  have c : Tendsto (fun n => BoxControl.length n / 2) atTop atTop :=
    m.atTop_div_const (by norm_num)
  have u : ∀ᶠ n in atTop, ∀ i, Clear (B.eight.plan i) (periods n n n) :=
    eventually_all.mpr fun i => large_clear (p.eight i)
  have z : ∀ᶠ n in atTop, (k:ℝ)*z₀.re ≤ D₁*z₁.re ∧ D₁*z₁.re ≤
      Dominance.price d₀ (σ*BoxControl.length n) * ‖B.eight.finite l (periods n n n)‖ := by
    filter_upwards [m.eventually g.adequate,c.eventually p.inside,u] with n e j y
    rw [cube_side] at y ⊢
    exact a.enclose w b.fixed y₀ y₁ b.partition e.1 e.2 j y
  have t := (Dominance.tends g.rank).comp (m.const_mul_atTop g.rate)
  exact ⟨z.exists.choose_spec.1,ge_of_tendsto
    (t.mul (B.eight.cubes h.scalar p.eight).norm) (z.mono fun _ a => a.2)⟩

theorem window_passage (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (h : Model l r n F ψ R₀) (v : ↑V₀ ≤ φ) :
    ∃ k Z q q₁, 0 < k ∧ k ≤ r ∧ 1 ≤ Z ∧ Passage (↑V₀) G h d₀ k Z q q₁ := by
  obtain ⟨Z,e,t⟩ := w.cluster p v
  obtain ⟨k,q,a,c,g,y,_,f⟩ := Frozen.classify h w.mesh v
  obtain ⟨q₁,d,b⟩ := Periodic.lattice h w.growing V₀ v
  exact ⟨k,Z,q,q₁,a,c,e,inferInstance,⟨_,_,_,w.refine v,p⟩,g,t,y,d,f,b⟩

#print axioms Passage.reflect
#print axioms window_passage

end YMCS.Marked.Corner.Clover
