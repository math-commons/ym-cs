import OrderedAll

/-!
# A total variation estimate from ordered sector masses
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

structure Loss (D J : ℝ) (q p : Fin n → ℝ) : Prop where
  larger : Probability q
  smaller : Probability p
  low : 1 ≤ J
  order : ∀ i, J*p i ≤ D*q i

lemma Loss.sum (b : Loss D₁ D₂ q q₁) :
    ∑ i, (D₁*q i-D₂*q₁ i) = D₁-D₂ := by
  rw [sum_sub_distrib,paid_sum b.larger,paid_sum b.smaller]

lemma Loss.cost (b : Loss D₁ D₂ q q₁) : D₂ ≤ D₁ := by
  rw [← sub_nonneg,← b.sum]
  exact sum_nonneg (fun i _ => sub_nonneg.mpr (b.order i))

lemma Loss.same (b : Loss D₁ D₂ q q₁) (e : D₁ = D₂) : q = q₁ := by
  have w := sum_eq_sum_iff_of_le (s:=univ) (fun i _ => b.order i)
  rw [paid_sum b.larger,paid_sum b.smaller] at w
  funext i
  have a := (w.mp e.symm i (mem_univ _)).symm
  rw [e] at a
  exact mul_left_cancel₀ (zero_lt_one.trans_le b.low).ne' a

theorem Loss.variation (b : Loss D₁ D₂ q q₁) :
    D₁ * ∑ i, |q i - q₁ i| ≤ 2*(D₁-D₂) := by
  have g : 0 ≤ D₁ := zero_le_one.trans (b.low.trans b.cost)
  have u (i) : D₁ * |q i - q₁ i| ≤ D₁*q i-D₂*q₁ i + (D₁-D₂)*q₁ i := by
    rw [← abs_of_nonneg g,← abs_mul,abs_of_nonneg g,abs_le]
    have v := mul_nonneg (sub_nonneg.mpr b.cost) (b.smaller.1 i)
    constructor <;> linarith only [b.order i,v]
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) (fun i _ => u i)).trans_eq ?_
  rw [sum_add_distrib,b.sum,paid_sum b.smaller,two_mul]

theorem losses (g : Scale (↑V₀) G T₀) (w : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a)
    (a : Reading (↑V₀) G h D₁ q) (b : Reading (↑V₀) H₁ h D₂ q₁) :
    Loss D₁ D₂ q q₁ ∨ Loss D₂ D₁ q₁ q := by
  rcases (Ultrafilter.eventually_or (f:=V₀)).mp
    (Eventually.of_forall fun i => le_total (volumeAt (G i)) (volumeAt (H₁ i))) with v|v
  · exact .inl ⟨a.prob,b.prob,b.lower,ordered_masses g w e a b v⟩
  exact .inr ⟨b.prob,a.prob,a.lower,ordered_masses w g (e.mono fun _ i => i.symm) b a v⟩

#print axioms Loss.sum
#print axioms Loss.cost
#print axioms Loss.same
#print axioms Loss.variation
#print axioms losses

end YMCS.Marked.Corner.Clover
