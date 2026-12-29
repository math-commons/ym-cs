import CalibrationLocate

/-!
# A single probability predictor, uniform over all meshes on a rank interval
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

theorem graph_realize (a : Refinement V₀ G h d₀ k q) (u : k ≤ t) (b : t < d₀)
    (v : Tendsto (fun i => calibrate d₀ t T₂ (G i)) (↑V₀) (𝓝 P₀))
    (w : D₁ ∈ Set.Icc (t:ℝ) (t+1:ℝ)) :
    ((P₀,D₁), response V₀ G h D₁) ∈ limitGraph d₀ t T₂ := by
  have e : (t:ℝ)+1 ≤ d₀ := by exact_mod_cast Nat.succ_le_of_lt b
  obtain ⟨J,x,y⟩ := all_thresholds a.least a.fine a.rank
    ((Nat.cast_le.mpr u).trans w.1) (w.2.trans e)
  have g := cube_scale a.fine x
  obtain ⟨Z,p,r⟩ := read_scale g h
  have z := tendsto_nhds_unique r.partition y
  subst Z
  have j : Occurs V₀ G h D₁ p := ⟨_,_,g,.of_forall fun _ => rfl,r⟩
  have c : Tendsto (fun i => (G i,J i)) (↑V₀) (inspections l t) :=
    inspect_iff.mpr ⟨a.fine,x,a.below.mp u⟩
  rw [j.respond]
  exact ⟨MapClusterPt.of_comp c ((v.prodMk_nhds y).prodMk_nhds
    (r.decoded T₂)).mapClusterPt,w⟩

structure Decoder (d t : ℕ) (T : RealTest h.S p₀ R₁) where
  predict : InputData d p₀ → Fin n → ℝ
  continuous : Continuous predict
  probability : ∀ x, Probability (predict x)
  valid : ∀ x q, (x,q) ∈ limitGraph d t T → predict x = q

theorem decoder_exists (a : Least l d₀) (b : t < d₀)
    (T : RealTest h.S p₀ R₁) : Nonempty (Decoder d₀ t T) := by
  have p : ∀ x q, (x,q) ∈ limitGraph d₀ t T → Probability q := by
    intro x q w
    obtain ⟨_,_,_,_,_,_,_,_,_,u⟩ := graph_point a b w
    exact u.prob
  obtain ⟨f,e,v,w⟩ := probability_decoder (limitGraph_closed _ _ T) p
    (fun _ _ _ => graph_unique a b) (Choice.reference h.scalar h.theory h.rep h.S).1
  exact ⟨f,e,v,w⟩

theorem Decoder.correct (D : Decoder d₀ t T₂) (a : Refinement V₀ G h d₀ k q)
    (u : k ≤ t) (b : t < d₀)
    (v : Tendsto (fun i => calibrate d₀ t T₂ (G i)) (↑V₀) (𝓝 P₀))
    (w : D₁ ∈ Set.Icc (t:ℝ) (t+1:ℝ)) :
    D.predict (P₀,D₁) = response V₀ G h D₁ :=
  D.valid _ _ (graph_realize a u b v w)

#print axioms graph_realize
#print axioms decoder_exists
#print axioms Decoder.correct

end YMCS.Marked.Corner.Clover
