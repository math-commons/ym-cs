import DominanceBounds

/-!
# A diverging physical window for joint mesh and volume limits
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

def aspect (w : Mesh 1) (a b : ℕ) (ρ : ℝ) :=
  (b:ℝ) / a * Real.exp (-(ρ * (w.a * a)))

structure Window (φ : Filter α) (G : α → Mesh 1) (L U : α → ℕ) (ρ : ℝ) : Prop where
  mesh : Tendsto (fun i => (G i).a) φ (𝓝 0)
  lower : Tendsto (fun i => (G i).a * L i) φ atTop
  sides : ∀ᶠ i in φ, ∀ d, number (G i) d ∈ Set.Icc (L i) (U i)
  small : Tendsto (fun i => aspect (G i) (L i) (U i) ρ) φ (𝓝 0)

lemma Window.growing (w : Window φ G L₀ U₀ ρ) : Growing φ G := by
  refine ⟨w.mesh,fun d => tendsto_atTop_mono' φ ?_ w.lower⟩
  filter_upwards [w.sides] with i y
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (y d).1) (G i).pos.le

lemma Window.upper (w : Window φ G L₀ U₀ ρ) :
    Tendsto (fun i => (G i).a * U₀ i) φ atTop := by
  refine tendsto_atTop_mono' φ ?_ w.lower
  filter_upwards [w.sides] with i y
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((y 0).1.trans (y 0).2)) (G i).pos.le

lemma Window.fits (w : Window φ G L₀ U₀ ρ) (p : 0 < H) :
    ∀ᶠ i in φ, lengthOf (Discrete.initial G H i) ≤ L₀ i := by
  have v := length_tends w.mesh p 1
  simp only [one_mul] at v
  filter_upwards [v.eventually (gt_mem_nhds (lt_add_one _)),
    w.lower.eventually (eventually_ge_atTop (H+1))] with i a b
  exact_mod_cast (mul_le_mul_iff_right₀ (G i).pos).mp (a.le.trans b)

lemma Window.fits_exp (w : Window φ G L₀ U₀ ρ) :
    ∀ᶠ i in φ, (U₀ i:ℝ) ≤ Real.exp (ρ*((G i).a*L₀ i)) * L₀ i := by
  filter_upwards [w.lower.eventually (eventually_gt_atTop 0),
    w.small.eventually (gt_mem_nhds zero_lt_one)] with i a b
  have z : 0 < (L₀ i:ℝ) := pos_of_mul_pos_right a (G i).pos.le
  unfold aspect at b
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul,div_lt_iff₀ z] at b
  exact b.le

#print axioms Window.growing
#print axioms Window.upper
#print axioms Window.fits
#print axioms Window.fits_exp

end YMCS.Marked.Corner.Clover
