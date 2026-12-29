import FiniteMeasurements

/-!
# Closed limiting graph built from all sufficiently fine large test cubes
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

abbrev InputData (d : ℕ) (j : Fin n) := Calibration d j × ℝ

def belowRank (l t : ℕ) (w : Mesh 1) :=
  ∃ k ≤ t, ∃ μ, Thermodynamic (beta 1 w.a) l k μ

abbrev Bench := Mesh 1 × ℕ

def inspections (l t : ℕ) : Filter Bench :=
  comap (fun a : Bench => a.1.a) (𝓝 0) ⊓
    comap (fun a : Bench => a.1.a*a.2) atTop ⊓ 𝓟 {a | belowRank l t a.1}

lemma inspect_iff {B : α → Bench} :
    Tendsto B φ (inspections l t) ↔ Tendsto (fun i => (B i).1.a) φ (𝓝 0) ∧
      Tendsto (fun i => (B i).1.a*(B i).2) φ atTop ∧
      ∀ᶠ i in φ, belowRank l t (B i).1 := by
  rw [inspections,tendsto_inf,tendsto_inf,tendsto_comap_iff,tendsto_comap_iff,
    tendsto_principal,and_assoc]
  rfl

def trialData (d t : ℕ) (T : RealTest h.S p₀ R₁) (a : Bench) : InputData d p₀ × (Fin n → ℝ) :=
  ((calibrate d t T a.1,bulkWeight l (cubeAt a.1 a.2)),
    T.decode (components T (regulator l id (cubeAt a.1 a.2))))

def limitGraph (d t : ℕ) (T : RealTest h.S p₀ R₁) :
    Set (InputData d p₀ × (Fin n → ℝ)) :=
  {y | MapClusterPt y (inspections l t) (trialData d t T) ∧ y.1.2 ∈ Set.Icc (t:ℝ) (t+1:ℝ)}

lemma limitGraph_closed (d t : ℕ) (T : RealTest h.S p₀ R₁) :
    IsClosed (limitGraph d t T) :=
  isClosed_setOf_clusterPt.inter
    (isClosed_Icc.preimage (continuous_snd.comp continuous_fst))

lemma Refinement.below (a : Refinement V₀ G h d₀ k q) :
    k ≤ t ↔ ∀ᶠ i in (V₀:Filter α), belowRank l t (G i) := by
  constructor
  · exact fun p => a.rank.mono fun _ x => ⟨k,p,x⟩
  intro u
  obtain ⟨_,⟨_,b⟩,_,e,_,c⟩ := (a.rank.and u).exists
  exact (b.unique c).le.trans e

lemma Reading.decoded (a : Reading φ G h D₁ q) (T : RealTest h.S p₀ R₁) :
    Tendsto (fun i => T.decode (components T (regulator l G i))) φ (𝓝 q) := by
  have e := (T.cont.tendsto _).comp (a.sample T)
  rw [show T.decode (components T _) = _ from T.exact _ a.prob] at e
  exact e

#print axioms inspect_iff
#print axioms limitGraph_closed
#print axioms Refinement.below
#print axioms Reading.decoded

end YMCS.Marked.Corner.Clover
