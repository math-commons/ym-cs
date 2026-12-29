import CalibrationChoose

/-!
# Selection of one calibrated family for a target of unknown limiting partition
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

structure Predictor (d : ℕ) (T : RealTest h.S p₀ R₁) where
  least : Least l d
  readout : ∀ j : ℕ, j < d → Decoder d j T

theorem predictor_exists (a : Least l d₀) (T : RealTest h.S p₀ R₁) :
    Nonempty (Predictor d₀ T) :=
  ⟨a,fun _ b => Classical.choice (decoder_exists a b T)⟩

def Predictor.atIndex (P : Predictor d₀ T₂) (j : ℕ) (z : ℝ) (v : Calibration d₀ p₀) :=
  if b : j < d₀ then (P.readout j b).predict (v,z) else h.S.weight

def Predictor.estimate (P : Predictor d₀ T₂) (w : Mesh 1) (z : ℝ) (δ : Calibration d₀ p₀) :=
  let j := intervalIndex l w z
  P.atIndex j z (calibrate d₀ j T₂ w + δ)

def Predictor.forecast (P : Predictor d₀ T₂) (w : Mesh 1) :=
  P.estimate w (bulkWeight l w) 0

theorem Predictor.valid (P : Predictor d₀ T₂) (w : Mesh 1) (z : ℝ) (δ : Calibration d₀ p₀) :
    Probability (P.estimate w z δ) := by
  unfold estimate atIndex
  dsimp only
  split
  · exact (P.readout _ _).probability _
  exact (Choice.reference h.scalar h.theory h.rep h.S).1

theorem Predictor.limit (P : Predictor d₀ T₂) (a : Refinement V₀ G h d₀ k q)
    (e : Occurs V₀ G h D₁ q₁) {Y : α → ℝ} (y : Tendsto Y (↑V₀) (𝓝 D₁))
    {δ : α → Calibration d₀ p₀} (v : Tendsto δ (↑V₀) (𝓝 0)) :
    Tendsto (fun i => P.estimate (G i) (Y i) (δ i)) (↑V₀) (𝓝 q₁) := by
  rcases a.choose e y with ⟨z,w⟩|⟨j,r,b,x,u⟩
  · subst D₁
    have p : k ≤ d₀ := Nat.cast_le.mp (a.range e).1
    rw [e.unique (a.corners p).2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [w] with i f
    simp only [estimate,atIndex,dif_neg (not_lt.mpr f)]
  obtain ⟨A,c,m⟩ := a.sweep r b
  have g := m.samples T₂
  have t := g.add v
  rw [add_zero] at t
  have d := ((P.readout j b).continuous.tendsto _).comp (t.prodMk_nhds y)
  rw [(P.readout j b).correct a r b g x,e.respond] at d
  refine d.congr' ?_
  filter_upwards [u] with i z
  simp only [Function.comp_apply,estimate,z]
  rw [atIndex,dif_pos b]

#print axioms predictor_exists
#print axioms Predictor.valid
#print axioms Predictor.limit

end YMCS.Marked.Corner.Clover
