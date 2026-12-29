import ThresholdDilate

/-!
# Integer endpoint limits of a trace curve on positive volume ratios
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

variable {J₀ J₁ : α → ℂ}

open Five.Exterior.Counts.Crossover (Least)

variable {q₂ q₃ : Fin n → ℝ} {W₀ : α → Mesh 1}

def activeCount (A : Fin d₀ → ℝ≥0) : ℕ := ∑ x ∈ bases A, multiplicity A x

lemma curve_small (A : Fin d₀ → ℝ≥0) :
    Tendsto (curve A) (𝓝[>] 0) (𝓝 (activeCount A:ℝ)) := by
  unfold activeCount
  rw [Nat.cast_sum]
  refine (series_small A (fun x => (multiplicity A x:ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z p
  exact (curve_series A p).symm

lemma curve_large (a : ListBound A₀) (u : 0 < d₀) :
    Tendsto (fun m : ℕ => curve A₀ m) atTop (𝓝 (Crossover.multiplicity A₀ 1:ℝ)) := by
  refine (series_large a u (fun x => (Crossover.multiplicity A₀ x:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m p
  exact (curve_series A₀ (by exact_mod_cast p : (0:ℝ) < m)).symm

lemma curve_bounds (a : ListBound A₀) (u : 0 < d₀) (v : 0 < C₀) :
    curve A₀ C₀ ∈ Set.Icc (Crossover.multiplicity A₀ 1:ℝ) (activeCount A₀:ℝ) := by
  rw [curve_series _ v,series]
  constructor
  · have w := single_le_sum (s:=bases A₀)
      (f:=fun x => (Crossover.multiplicity A₀ x:ℝ) * x^C₀)
      (fun x e => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (bases_pos A₀ x e).le _))
      (base_unit a u)
    simpa only [Real.one_rpow,mul_one] using w
  unfold activeCount
  rw [Nat.cast_sum]
  exact sum_le_sum fun x e => mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.rpow_le_one (bases_pos A₀ x e).le (base_le_one a x e) v.le)

lemma curve_continuous (A : Fin d₀ → ℝ≥0) : ContinuousOn (curve A) (Set.Ioi 0) := by
  unfold curve
  exact continuousOn_finsetSum _ fun _ _ =>
    continuousOn_const.rpow continuousOn_id fun _ p => .inr p

theorem curve_covers (a : ListBound A₀) (u : 0 < d₀)
    (e : (Crossover.multiplicity A₀ 1:ℝ) < D₁) (f : D₁ < activeCount A₀) :
    ∃ z : ℝ, 0 < z ∧ curve A₀ z = D₁ := by
  obtain ⟨m,p,t⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((curve_large a u).eventually (gt_mem_nhds e))).exists
  obtain ⟨w,b,h⟩ := ((show ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Set.Ioi 0 from self_mem_nhdsWithin).and
    ((curve_small A₀).eventually (lt_mem_nhds f))).exists
  exact isPreconnected_Ioi.intermediate_value
    (show (m:ℝ) ∈ Set.Ioi 0 from (show (0:ℝ) < m by exact_mod_cast p)) b
    (curve_continuous A₀) (show D₁ ∈ Set.Icc (curve A₀ m) (curve A₀ w) from ⟨le_of_lt t,le_of_lt h⟩)

#print axioms curve_small
#print axioms curve_large
#print axioms curve_bounds
#print axioms curve_continuous
#print axioms curve_covers

end YMCS.Marked.Corner.Clover
