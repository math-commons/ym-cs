import FiniteClosed

/-!
# Extending a closed, single-valued relation with probability outputs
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

variable {X₁ : Type} [TopologicalSpace X₁]
variable {L : Set (X₁ × (Fin n → ℝ))}

def possible (L : Set (X₁ × (Fin n → ℝ))) := {x | ∃ q, (x,q) ∈ L}

lemma probability_box (a : Probability q) : q ∈ Set.Icc (0:Fin n → ℝ) 1 := by
  refine ⟨a.1,fun i => ?_⟩
  exact (single_le_sum (f:=q) (fun j _ => a.1 j) (mem_univ i)).trans_eq a.2

lemma possible_closed (a : IsClosed L) (b : ∀ x q, (x,q) ∈ L → Probability q) :
    IsClosed (possible L) := by
  refine isClosed_iff_ultrafilter.mpr fun x v e t => ?_
  let g (y : X₁) := if p : y ∈ possible L then (show ∃ q, (y,q) ∈ L from p).choose
    else (0 : Fin n → ℝ)
  have y : ∀ᶠ i in (v:Filter X₁), (i,g i) ∈ L := by
    filter_upwards [t] with i r
    dsimp only [g]
    rw [dif_pos r]
    exact (show ∃ q, (i,q) ∈ L from r).choose_spec
  have u : Set.Icc (0:Fin n → ℝ) 1 ∈ v.map g :=
    y.mono fun i p => probability_box (b i (g i) p)
  obtain ⟨q,_,w⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (v.map g) u
  have z : Tendsto g (↑v) (𝓝 q) := w
  exact ⟨q,a.mem_of_tendsto ((tendsto_id.mono_right e).prodMk_nhds z) y⟩

lemma possible_continuous (a : IsClosed L) (b : ∀ x q, (x,q) ∈ L → Probability q)
    (f : X₁ → Fin n → ℝ) (p : ∀ x q, (x,q) ∈ L → f x = q) : ContinuousOn f (possible L) := by
  rw [continuousOn_iff_isClosed]
  intro U e
  let M := L ∩ Prod.snd ⁻¹' U
  refine ⟨possible M,possible_closed (a.inter (e.preimage continuous_snd))
    (fun x q g => b x q g.1),?_⟩
  ext x
  constructor
  · rintro ⟨z,w⟩
    obtain ⟨q,v⟩ := w
    exact ⟨⟨q,v,show q ∈ U by rw [← p x q v];exact z⟩,q,v⟩
  rintro ⟨⟨q,v,z⟩,w⟩
  refine ⟨?_,w⟩
  rw [Set.mem_preimage,p x q v]
  exact z

#print axioms probability_box
#print axioms possible_closed
#print axioms possible_continuous

end YMCS.Marked.Corner.Clover
