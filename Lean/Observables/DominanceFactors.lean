import DominanceWindow

/-!
# The multiplicative corrections vanish on the physical window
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

def ratioCost (w : Mesh 1) (k a b : ℕ) (σ : ℝ) :=
  stretchCost k (σ*w.a) a b ^ 3

def upperCost (w : Mesh 1) (k b : ℕ) (σ : ℝ) := Real.exp (toll k (σ*w.a) b)

lemma ratio_eq (w : Mesh 1) (k a b : ℕ) (σ : ℝ) :
    ratioCost w k a b σ =
      Real.exp (aspect w a b (stretch k σ)*(15*Real.log (k+1:ℝ))) ^ 3 := by
  rw [ratioCost,stretchCost,Five.Exterior.Counts.toll,aspect,Dominance.stretch_eq,
    Dominance.stretch_eq k σ]
  congr 2
  ring_nf

lemma Window.ratio (w : Window φ G L₀ U₀ (stretch k₀ σ)) :
    Tendsto (fun i => ratioCost (G i) k₀ (L₀ i) (U₀ i) σ) φ (𝓝 1) := by
  have v := (((Real.continuous_exp.tendsto _).comp
    (w.small.mul_const (15*Real.log (k₀+1:ℝ)))).pow 3)
  rw [zero_mul,Real.exp_zero,one_pow] at v
  simpa only [ratio_eq,Function.comp_def] using v

lemma Window.cost (w : Window φ G L₀ U₀ (stretch k₀ σ)) (p : 0 < k₀) (q : 0 < σ) :
    Tendsto (fun i => upperCost (G i) k₀ (U₀ i) σ) φ (𝓝 1) := by
  have t := w.upper.const_mul_atTop (Five.Exterior.Counts.stretch_pos p q)
  have u := (Real.tendsto_exp_neg_atTop_nhds_zero.comp t).const_mul
    (15*Real.log (k₀+1:ℝ))
  rw [mul_zero] at u
  have b := (Real.continuous_exp.tendsto _).comp u
  rw [Real.exp_zero] at b
  refine b.congr fun i => ?_
  simp only [Function.comp_apply,upperCost,Five.Exterior.Counts.toll]
  rw [Dominance.stretch_eq k₀ σ,Dominance.stretch_eq k₀ (σ * (G i).a)]
  simp only [mul_assoc]

lemma Window.frame (w : Window φ G L₀ U₀ (stretch k₀ σ))
    (g : Start l k₀ σ H) (b : Enough k₀ (σ*H)) :
    ∀ᶠ i in φ, Frame (beta 1 (G i).a) l k₀ (L₀ i) (U₀ i) (σ*(G i).a) := by
  filter_upwards [w.fits g.pos,w.sides,w.fits_exp,g.begins w.mesh,
    b.late (length_tends w.mesh g.pos σ)] with i f s u a v
  refine Dominance.framed a (v.large a.floor) f ((s 0).1.trans (s 0).2) ?_
  rw [Dominance.stretch_eq k₀ (σ*(G i).a)]
  rw [Dominance.stretch_eq k₀ σ] at u
  simpa only [mul_assoc] using u

#print axioms ratio_eq
#print axioms Window.ratio
#print axioms Window.cost
#print axioms Window.frame

end YMCS.Marked.Corner.Clover
