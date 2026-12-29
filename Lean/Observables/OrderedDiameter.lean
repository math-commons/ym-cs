import OrderedLosses

/-!
# The diameter of the sector readings controls the change of every mixture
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
open Five.Exterior.Counts hiding series
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

variable {D₂ : ℝ}

variable {ι : Type} {η : Filter ι} {V₁ : Ultrafilter ι}
variable {c₁ : ι → ℝ → ℝ} {c₂ : ℝ → ℝ}
variable {u₁ : ι → (Fin n → ℝ) → ℝ} {u₂ : (Fin n → ℝ) → ℝ}

variable {O' : α → Observation 1 m}

variable {D₃ : α → Period} {η₀ : α → Filter ι} {G₀ : ι → Mesh 1}
open Five.Exterior.LimitRank (Fast pref)

variable {P₁ : Period → ℝ} {z₃ : ℝ}
open Five.Exterior.Counts (reading)

open Five.Exterior.Counts.Crossover (series_unique curve_series multiplicity longer bases_pos)
variable {C₁ C₂ : Fin n → ℝ → ℝ}

variable {T₁ : α → ℕ}

variable {L₁ U₁ : α → ℕ} {w' : Mesh 1}
variable {m₁ m₂ m₃ m₄ : ℕ}

open Five.Exterior.Counts.Crossover (volumeAt)

variable {x₀ : StateWord}
open Choice (character)

lemma mass_sum_bound (b : Fin n → ℝ) (f : Fin n → ℂ)
    (a : ∀ i, 0 ≤ b i) (v : ∀ i, ‖f i‖ ≤ C₀) :
    ‖∑ i, (b i:ℂ) * f i‖ ≤ (∑ i, b i) * C₀ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (a i)]
  exact mul_le_mul_of_nonneg_left (v i) (a i)

def Diameter (S : Sectors F ψ R₀ n) (x : StateWord) (M : ℝ) :=
  ∀ i j, ‖character S i x - character S j x‖ ≤ M

lemma Diameter.inside (d : Diameter S x₀ C₀) (v : Probability q) (i : Fin n) :
    ‖character S i x₀ - mixture S q x₀‖ ≤ C₀ := by
  have t := mass_sum_bound q (fun j => character S i x₀ - character S j x₀) v.1 (d i)
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,← Complex.ofReal_sum,v.2,
    Complex.ofReal_one,one_mul] at t
  exact t

theorem Loss.diameter (b : Loss D₁ D₂ q q₁) (d : Diameter S x₀ C₀) :
    D₁ * ‖mixture S q x₀ - mixture S q₁ x₀‖ ≤ (D₁-D₂)*C₀ := by
  have t := mass_sum_bound (fun i => D₁*q i - D₂*q₁ i)
    (fun i => character S i x₀ - mixture S q₁ x₀) (fun i => sub_nonneg.mpr (b.order i))
      (d.inside b.smaller)
  rw [b.sum] at t
  have u : (∑ i, ((D₁*q i - D₂*q₁ i:ℝ):ℂ) * (character S i x₀ - mixture S q₁ x₀)) =
      D₁ * (mixture S q x₀ - mixture S q₁ x₀) := by
    simp only [mul_sub _ _ (mixture S q₁ x₀),sum_sub_distrib,← Finset.sum_mul,
      ← Complex.ofReal_sum,b.sum]
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,sum_sub_distrib,
      mul_assoc,← Finset.mul_sum,Choice.mixture]
    ring
  rw [u,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (b.low.trans b.cost))] at t
  exact t

#print axioms mass_sum_bound
#print axioms Diameter.inside
#print axioms Loss.diameter

end YMCS.Marked.Corner.Clover
