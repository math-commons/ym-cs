import AmplitudeLimits

/-!
# The permanent share of each sector at the unit base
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

lemma Amplitudes.permanent (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) (d : FixedRank (↑V₀) G l k) (u : Probability q)
    (w : Converges (↑V₀) (firstVolume l G) (mixture h.S q)) (i : Fin n) :
    (k:ℝ)*q i ≤ C₁ i 1 := by
  apply ge_of_tendsto (series_large a.list a.domain.rank (C₁ i))
  filter_upwards [eventually_gt_atTop 0] with m p
  have x := a.scale.longer p
  obtain ⟨q₁,y,z⟩ := a.law h x
  have c := (a.limits _ _ x).2
  obtain ⟨U,t,_⟩ := x.1.window a.domain
  have e : Passage (↑V₀) (fun i => longer (G i) p) h d₀ k (curve A₀ m) q q₁ :=
    ⟨inferInstance,⟨_,_,_,t,a.domain⟩,d,c,u,y.prob,w,z⟩
  rw [← b.price _ _ y]
  exact (e.bounds i).1

lemma Amplitudes.nonincreasing (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) (i : Fin n) :
    Antitone (series (bases A₀) (C₁ i)) := by
  intro x y e
  exact sum_le_sum fun t g => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (bases_pos _ t g) (base_le_one a.list t g) e)
    (b.nn i _ g)

lemma Amplitudes.all_prices (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) (d : FixedRank (↑V₀) G l k) (u : Probability q)
    (w : Converges (↑V₀) (firstVolume l G) (mixture h.S q)) (i : Fin n) (z : ℝ) (p : 0 ≤ z) :
    (k:ℝ)*q i ≤ series (bases A₀) (C₁ i) z ∧
      series (bases A₀) (C₁ i) z ≤ (d₀:ℝ)*h.S.weight i := by
  have y := base_unit a.list a.domain.rank
  have t := single_le_sum (f:=fun x : ℝ => C₁ i x*x^z)
    (fun x g => mul_nonneg (b.nn i _ g) (Real.rpow_nonneg (bases_pos _ x g).le _)) y
  rw [Real.one_rpow,mul_one] at t
  refine ⟨(b.permanent a d u w i).trans t, (b.nonincreasing a i p).trans ?_⟩
  simpa only [series,Real.rpow_zero,mul_one] using b.cap a i

#print axioms Amplitudes.permanent
#print axioms Amplitudes.nonincreasing
#print axioms Amplitudes.all_prices

end YMCS.Marked.Corner.Clover
