import DominanceBox

/-!
# The partition weights have compact limits inside a physical window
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

structure Domain (l d : ℕ) (σ : ℝ) : Prop where
  rank : 0 < d
  rate : 0 < σ
  holds : ∀ᶠ L in atTop, Start l d σ L

theorem domain (s : Scalar l r) : ∃ d σ, d ≤ r ∧ Domain l d σ := by
  obtain ⟨d,σ,a,b,c,u⟩ := Five.Exterior.Counts.physical s
  exact ⟨d,σ,b,a,c,u⟩

lemma Domain.adequate (a : Domain l d₀ σ) :
    ∀ᶠ L in atTop, Start l d₀ σ L ∧ Enough d₀ (σ*L) :=
  a.holds.and (Dominance.enough_late a.rank a.rate)

lemma Window.refine {φ' : Filter α} (w : Window φ G L₀ U₀ ρ) (u : φ' ≤ φ) :
    Window φ' G L₀ U₀ ρ :=
  ⟨w.mesh.mono_left u,w.lower.mono_left u,w.sides.filter_mono u,w.small.mono_left u⟩

lemma Window.compact (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ) :
    ∀ᶠ i in φ, bulkWeight l (G i) ∈ Set.Icc 1 (Real.exp (5*Real.log (d₀+1:ℝ))) := by
  obtain ⟨_,a,b⟩ := p.adequate.exists
  filter_upwards [w.frame a b,w.sides] with i v y
  obtain ⟨J,h,_,u⟩ := v.reach
  have z (d) : number (G i) d ∈ Set.Icc (L₀ i) J := ⟨(y d).1,(y d).2.trans u⟩
  have k (d) := h.floor.trans (z d).1
  exact ⟨Real.one_le_exp_iff.mpr (Five.Exterior.Counts.excess_nonneg h.nn _
    (k 2) (k 0) (k 1)),Real.exp_le_exp.mpr (h.upper (z 2) (z 0) (z 1))⟩

theorem Window.cluster (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (v : ↑V₀ ≤ φ) :
    ∃ Z : ℝ, 1 ≤ Z ∧ Tendsto (fun i => bulkWeight l (G i)) (↑V₀) (𝓝 Z) := by
  obtain ⟨z,a,b⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=Real.exp (5*Real.log (d₀+1:ℝ)))).ultrafilter_le_nhds
    (V₀.map (fun i => bulkWeight l (G i))) (le_principal_iff.mpr ((w.compact p).filter_mono v))
  exact ⟨z,a.1,b⟩

#print axioms domain
#print axioms Domain.adequate
#print axioms Window.refine
#print axioms Window.compact
#print axioms Window.cluster

end YMCS.Marked.Corner.Clover
