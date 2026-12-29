import AmplitudeTargets

/-!
# Endpoint sums for the marked finite volume profile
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

lemma base_le_one (a : ListBound A₀) (x : ℝ) (p : x ∈ bases A₀) : x ≤ 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp p).2
  exact NNReal.coe_le_coe.mpr (a.1 i)

lemma base_unit (a : ListBound A₀) (p : 0 < d₀) : 1 ∈ bases A₀ :=
  mem_erase.mpr ⟨one_ne_zero,mem_image.mpr ⟨⟨0,p⟩,mem_univ _,by rw [a.2 _ rfl];rfl⟩⟩

lemma series_small (A : Fin d₀ → ℝ≥0) (b : ℝ → ℝ) :
    Tendsto (series (bases A) b) (𝓝[>] 0) (𝓝 (∑ x ∈ bases A, b x)) := by
  refine (tendsto_finsetSum (f:=fun x z => b x*x^(z:ℝ)) (x:=𝓝 0)
    (a:=b) (bases A) ?_).mono_left nhdsWithin_le_nhds
  intro x h
  simpa only [Real.rpow_zero,mul_one] using
    ((Real.continuous_const_rpow (bases_pos A x h).ne').tendsto 0).const_mul (b x)

lemma series_large (a : ListBound A₀) (p : 0 < d₀) (b : ℝ → ℝ) :
    Tendsto (fun m : ℕ => series (bases A₀) b m) atTop (𝓝 (b 1)) := by
  have h (x : ℝ) (v : x ∈ bases A₀) :
      Tendsto (fun m : ℕ => b x*x^(m:ℝ)) atTop (𝓝 (if x = 1 then b 1 else 0)) := by
    by_cases i : x = 1
    · simp [i]
    simpa only [Real.rpow_natCast,if_neg i,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (bases_pos A₀ _ v).le
        (lt_of_le_of_ne (base_le_one a _ v) i)).const_mul (b x)
  have y := tendsto_finsetSum _ h
  simpa only [series,sum_ite_eq', if_pos (base_unit a p)] using y

theorem Amplitudes.cap (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) (i : Fin n) :
    ∑ x ∈ bases A₀, C₁ i x ≤ (d₀:ℝ)*h.S.weight i := by
  apply le_of_tendsto (series_small A₀ (C₁ i))
  filter_upwards [self_mem_nhdsWithin] with z p
  exact b.upper a (a.scale.inset p) (a.scale.target p) i

#print axioms base_le_one
#print axioms base_unit
#print axioms series_small
#print axioms series_large
#print axioms Amplitudes.cap

end YMCS.Marked.Corner.Clover
