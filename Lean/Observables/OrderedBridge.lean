import AmplitudeTable

/-!
# Connecting distant boxes through corrected cube readings at all intervening counts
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

lemma bridge_paid (a : Ready (beta 1 w.a) l d₀ k M)
    (u : Enough d₀ (M*k)) (h : Squared r f) (e : 2*(r+1) < k)
    (b : Frame (beta 1 w.a) l d₀ m₁ m₂ M)
    (c : Frame (beta 1 w.a) l d₀ m₃ m₄ M) (i : k ≤ m₁) (p : m₂ ≤ m₃)
    (x : ∀ j, number w j ∈ Set.Icc m₁ m₂)
    (y : ∀ j, number w' j ∈ Set.Icc m₃ m₄) :
    Dominance.paid (beta 1 w.a) l f (number w' 0) (number w' 1) (number w' 2) ≤
      stretchCost d₀ M m₃ m₄ ^ 3 * (Real.exp (toll d₀ M m₂) *
        (stretchCost d₀ M m₁ m₂ ^ 3 *
          Dominance.paid (beta 1 w.a) l f (number w 0) (number w 1) (number w 2))) := by
  have g := i.trans b.low
  have o := g.trans p
  have q := Dominance.paid_nn h a.nn l m₃ m₃ (e.trans_le o)
  have v : Dominance.paid (beta 1 w.a) l f m₃ m₃ m₃ ≤
      Dominance.correctedRead (beta 1 w.a) l d₀ M f m₃ :=
    le_mul_of_one_le_left q (Real.one_le_exp_iff.mpr (toll_nn ..))
  refine (c.nested h (e.trans_le o) le_rfl le_rfl le_rfl
    (y 0).1 (y 1).1 (y 2).1 (y 0).2 (y 1).2 (y 2).2).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _))
  refine (v.trans (Dominance.corrected_down a (u.large a.floor) h e g p)).trans ?_
  exact mul_le_mul_of_nonneg_left (b.nested h (e.trans_le i)
    (x 0).1 (x 1).1 (x 2).1 (x 0).2 (x 1).2 (x 2).2 le_rfl le_rfl le_rfl)
      (Real.exp_pos _).le

#print axioms bridge_paid

end YMCS.Marked.Corner.Clover
