import FiniteSeries

/-!
# The constant moment of every row is fixed by the reference hierarchy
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

open Five.Exterior.Counts.Crossover (monoSum monoSum_eq spectrumSet spectrumSet_mem
  spectrumSet_card spectrumSet_eq finite_curve)
variable {A₁ : Fin d₀ → ℝ≥0}

def CompleteRows (S : Sectors F ψ R₀ n) (A : Fin d₀ → ℝ≥0)
    (c : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, monoSum (spectrumSet A) (c i) 0 = (d₀:ℝ) * S.weight i

lemma Allocation.complete (a : Allocation V₀ G h A₀ k q C₁) : CompleteRows h.S A₀ C₁ := by
  intro i
  rw [← a.rows]
  simp only [monoSum,pow_zero,mul_one]
  refine sum_subset ?_ ?_
  · intro x e
    by_cases y : x = 0
    · rw [y]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_erase.mpr ⟨y,e⟩)
  intro x e t
  have v := a.columns _ e
  rw [spectrumSet_mem,not_lt,Nat.le_zero] at t
  rw [t,Nat.cast_zero] at v
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => a.nn j x e)).mp v i (mem_univ _)

lemma positive_monoSum (A : Fin d₀ → ℝ≥0) (b : ℝ → ℝ) (u : 0 < m) :
    monoSum (spectrumSet A) b m = series (bases A) b m := by
  simp only [monoSum,series,Real.rpow_natCast]
  symm
  refine sum_subset (erase_subset _ _) ?_
  intro x e t
  have p : x = 0 := by
    by_contra y
    exact t (mem_erase.mpr ⟨y,e⟩)
  rw [p,zero_pow u.ne',mul_zero]

theorem CompleteRows.recover (a : CompleteRows S A₀ C₁) (b : CompleteRows S A₁ C₂)
    (e : curve A₀ = curve A₁) (v : ∀ m : ℕ, 0 < m → m < d₀ →
      ∀ i, series (bases A₀) (C₁ i) m = series (bases A₁) (C₂ i) m)
    (z : ℝ) (i : Fin n) :
    series (bases A₀) (C₁ i) z = series (bases A₁) (C₂ i) z := by
  have t := spectrumSet_eq e
  have w : Set.EqOn (C₁ i) (C₂ i) (spectrumSet A₀) := by
    refine monoSum_eq fun j p => ?_
    rw [t]
    rcases Nat.eq_zero_or_pos j with r|r
    · rw [r,b i,← t,a i]
    rw [positive_monoSum A₁ (C₂ i) r,← t,positive_monoSum _ _ r]
    exact v j r (p.trans_le (spectrumSet_card _)) i
  have y : bases A₀ = bases A₁ := congrArg (fun s : Finset ℝ => s.erase 0) t
  rw [series,series,← y]
  exact sum_congr rfl fun _ r => congrArg (· * _) (w (mem_of_mem_erase r))

#print axioms Allocation.complete
#print axioms positive_monoSum
#print axioms CompleteRows.recover

end YMCS.Marked.Corner.Clover
