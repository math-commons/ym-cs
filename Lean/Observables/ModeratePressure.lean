import ModerateReadings

/-!
# Removing the unknown pressure with one replicated trace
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

def deficitBound (w : Mesh 1) (l : ℕ) (z : ℝ) (t m : ℕ) :=
  Real.log (reading w l z t t t 1) - Real.log (reading w l z t t t m) / m

lemma echo_lower (w : Mesh 1) (l : ℕ) (z : ℝ) (p : 2 ≤ t) (g : 0 < m) :
    deficitBound w l z t m ≤ excessAt (beta 1 w.a) l t t t := by
  have a : 0 < t := by omega
  have f := excess_nonneg (Stencil.beta_pos w).le (l:ℤ)
    (p.trans (Nat.le_mul_of_pos_left t g)) p p
  have b : 0 < (m:ℝ) := by exact_mod_cast g
  rw [deficitBound, sub_le_comm, le_div_iff₀ b, Five.Exterior.Counts.reading, Five.Exterior.Counts.reading, Real.log_exp,
    Real.log_exp, Stress.panel, Stress.panel, ShortTrace.normalized, ShortTrace.normalized,
    ShortTrace.dim_size t t a g, ShortTrace.dim_size t t a one_pos, one_mul]
  unfold excessAt Stress.leafLog at f ⊢
  push_cast at f ⊢
  linarith only [f]

lemma window_lower (y : Frame (beta 1 w.a) l d₀ s t M)
    (a : ∀ j, number w j ∈ Set.Icc s t) (g : 0 < m) (z : ℝ) :
    deficitBound w l z t m ≤ Real.log (bulkWeight l w) + (t:ℝ)/s * toll d₀ M s := by
  obtain ⟨J,p,u,q⟩ := y.reach
  have c (i) : (t:ℝ) - number w i ≤ t := sub_le_self _ (by positivity)
  have b := p.compare u (a 2).1 (a 0).1 (a 1).1 (a 2).2 (a 0).2 (a 1).2 q q q
    (c 2) (c 0) (c 1)
  have v : 0 < (s:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) p.floor
  refine (echo_lower w l z (p.floor.trans y.low) g).trans ?_
  rw [bulkWeight,Real.log_exp, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ v,
    mul_comm _ (s:ℝ)]
  exact b

#print axioms echo_lower
#print axioms window_lower

end YMCS.Marked.Corner.Clover
