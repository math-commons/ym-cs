import AmplitudeEndpoints

/-!
# Completing the sector table at the base zero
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

def levels (A : Fin d₀ → ℝ≥0) := insert 0 (bases A)

lemma multiplicities (A : Fin d₀ → ℝ≥0) :
    ∑ x ∈ levels A, multiplicity A x = d₀ := by
  have p (i : Fin d₀) (_ : i ∈ univ) : (A i:ℝ) ∈ levels A := by
    by_cases t : (A i:ℝ) = 0
    · rw [t];exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_erase.mpr ⟨t,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
  have y := Finset.sum_fiberwise_of_maps_to p (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,Crossover.multiplicity] using y

lemma zero_absent (A : Fin d₀ → ℝ≥0) : 0 ∉ bases A := notMem_erase _ _

def fillZero (S : Sectors F ψ R₀ n) (A : Fin d₀ → ℝ≥0) (C : Fin n → ℝ → ℝ)
    (i : Fin n) (x : ℝ) :=
  if x = 0 then (d₀:ℝ)*S.weight i - ∑ y ∈ bases A, C i y else C i x

lemma filled (S : Sectors F ψ R₀ n) (A : Fin d₀ → ℝ≥0)
    (c : Fin n → ℝ → ℝ) (i : Fin n) :
    Set.EqOn (fillZero S A c i) (c i) (bases A) :=
  fun _ y => if_neg (mem_erase.mp y).1

lemma filled_row (S : Sectors F ψ R₀ n) (A : Fin d₀ → ℝ≥0)
    (c : Fin n → ℝ → ℝ) (i : Fin n) :
    ∑ x ∈ levels A, fillZero S A c i x = (d₀:ℝ)*S.weight i := by
  rw [levels,sum_insert (zero_absent A),sum_congr (s₁:=bases A) rfl
    (fun _ g => filled S A c i g)]
  simp [fillZero]

lemma Amplitudes.filled_column (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) :
    ∀ x ∈ levels A₀, ∑ i, fillZero h.S A₀ C₁ i x = (multiplicity A₀ x:ℝ) := by
  intro x v
  rcases mem_insert.mp v with rfl|w
  · simp only [fillZero,if_true,sum_sub_distrib,
      paid_sum (Choice.reference h.scalar h.theory h.rep h.S).1]
    rw [sum_comm,sum_congr rfl (b.columns a)]
    have m := multiplicities A₀
    rw [levels,sum_insert (zero_absent A₀)] at m
    rw [sub_eq_iff_eq_add]
    exact_mod_cast m.symm
  exact (sum_congr rfl fun i _ => filled h.S A₀ C₁ i w).trans (b.columns a x w)

#print axioms multiplicities
#print axioms zero_absent
#print axioms filled
#print axioms filled_row
#print axioms Amplitudes.filled_column

end YMCS.Marked.Corner.Clover
