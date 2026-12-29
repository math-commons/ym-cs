import CalibrationIndex

/-!
# Validity of the selected interval up to both boundary points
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

variable {q₄ : Fin n → ℝ} {k₁ : ℕ}

open Periodic (RealTest Readings few Reads)
variable {R₁ : Fin n → StateWord}

variable {P₀ : Calibration d₀ p₀} {B₀ : InputData d₀ p₀}
variable {T₂ : RealTest h.S p₀ R₁}

theorem Refinement.choose {Y : α → ℝ} (a : Refinement V₀ G h d₀ k q)
    (w : Occurs V₀ G h D₁ q₁) (y : Tendsto Y (↑V₀) (𝓝 D₁)) :
    (D₁ = d₀ ∧ ∀ᶠ i in (V₀:Filter α), d₀ ≤ intervalIndex l (G i) (Y i)) ∨
    (∃ t, k ≤ t ∧ t < d₀ ∧ D₁ ∈ Set.Icc (t:ℝ) (t+1:ℝ) ∧
      ∀ᶠ i in (V₀:Filter α), intervalIndex l (G i) (Y i) = t) := by
  obtain ⟨lo,hi⟩ := a.range w
  have h₀ := (w.loss w le_rfl).low
  obtain ⟨t,p,v⟩ := choose_floor y (zero_lt_one.trans_le h₀) hi
  rcases lt_or_ge t d₀ with e|e
  · rcases le_or_gt k t with b|b
    · refine .inr ⟨t,b,e,v,?_⟩
      filter_upwards [p,a.crossing b e] with i f r
      rw [intervalIndex,f,if_neg r]
    have g : (t:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt b
    have z : D₁ = (↑(t+1:ℕ):ℝ) := by
      push_cast
      exact v.2.antisymm (g.trans lo)
    have r : ∀ᶠ i in (V₀:Filter α), intervalIndex l (G i) (Y i) = t+1 := by
      filter_upwards [p,a.rank] with i f j
      obtain ⟨_,c⟩ := j
      rw [intervalIndex,f,if_pos (rank_above c b)]
    rcases (Nat.succ_le_of_lt e).eq_or_lt with j|j
    · exact .inl ⟨z.trans (by exact_mod_cast j),r.mono fun _ f => (by omega)⟩
    exact .inr ⟨t+1,Nat.cast_le.mp (lo.trans_eq z),j,by rw [z];exact ⟨le_rfl,by linarith⟩,r⟩
  refine .inl ⟨hi.antisymm ((Nat.cast_le.mpr e).trans v.1),?_⟩
  filter_upwards [p] with i f
  rw [intervalIndex,f]
  split <;> omega

#print axioms Refinement.choose

end YMCS.Marked.Corner.Clover
