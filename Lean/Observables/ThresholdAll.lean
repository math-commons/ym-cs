import ThresholdApproximate

/-!
# Every point of the closed rank interval is achieved on a cube schedule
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

def chosenIndex (l : ℕ) (z : ℝ) (w : Mesh 1) :=
  if t : qualifies l z w (precisionAt l z w) then Classical.choose t else 0

lemma chosen_spec (y : qualifies l C₀ w (precisionAt l C₀ w)) :
    (precisionAt l C₀ w:ℝ) ≤ w.a * chosenIndex l C₀ w ∧
    dist (bulkWeight l (cubeAt w (chosenIndex l C₀ w))) C₀ < 1 / (precisionAt l C₀ w + 1:ℝ) := by
  rw [chosenIndex,dif_pos y]
  exact Classical.choose_spec y

theorem all_thresholds (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (d : FixedRank φ G l k) (u : (k:ℝ) ≤ C₀) (q : C₀ ≤ d₀) :
    ∃ T : α → ℕ, Tendsto (fun i => (G i).a * T i) φ atTop ∧
      Tendsto (fun i => bulkWeight l (cubesAt G T i)) φ (𝓝 C₀) := by
  obtain ⟨t,b⟩ := precision_tends a v d u q
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp t
  refine ⟨fun i => chosenIndex l C₀ (G i),tendsto_atTop_mono' φ
    (b.mono fun _ y => (chosen_spec y).1) z,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have e : Tendsto (fun i => (precisionAt l C₀ (G i):ℝ)+1) φ atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) z
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (b.mono fun _ y => (chosen_spec y).2.le) (e.const_div_atTop 1)

#print axioms chosen_spec
#print axioms all_thresholds

end YMCS.Marked.Corner.Clover
