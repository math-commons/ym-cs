import ClosedDecoder

/-!
# Real calibration measurements on one family of stretched threshold cubes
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

abbrev Copies (d : ℕ) := {m : Fin d // 0 < m.val}
abbrev Further (d : ℕ) := {m : Fin d // 1 < m.val}

abbrev Calibration (d : ℕ) (j : Fin n) :=
  (Further d → ℝ) × (Copies d → Readings j)

def components (T : RealTest S p₀ R₁) (A : StateWord → ℂ) :=
  T.observe (few p₀ R₁ A)

def calibrate (d t : ℕ) (T : RealTest h.S p₀ R₁) (w : Mesh 1) : Calibration d p₀ :=
  (fun m => bulkWeight l (replicateBox l id t (zero_lt_one.trans m.prop) w),
   fun m => components T (regulator l (replicateBox l id t m.prop) w))

def sampleLimits (T : RealTest S p₀ R₁) (A : Fin d₀ → ℝ≥0)
    (p : ℝ → Fin n → ℝ) : Calibration d₀ p₀ :=
  (fun m => curve A (m.val.val:ℝ),
   fun m => components T (mixture S (p (curve A (m.val.val:ℝ)))))

lemma Reading.sample (a : Reading φ G h D₁ q) (T : RealTest h.S p₀ R₁) :
    Tendsto (fun i => components T (regulator l G i)) φ
      (𝓝 (components T (mixture h.S q))) :=
  T.limit (Reads.basic φ _ _ _) a.hierarchy

theorem Sweep.samples (a : Sweep V₀ G h t A₀ C₁) (T : RealTest h.S p₀ R₁) :
    Tendsto (fun i => calibrate d₀ t T (G i)) (↑V₀)
      (𝓝 (sampleLimits T A₀ (response V₀ G h))) := by
  exact (tendsto_pi_nhds.mpr (fun m : Further d₀ =>
    (a.copies m.val.val (zero_lt_one.trans m.prop)).partition)).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun m : Copies d₀ => (a.copies m.val.val m.prop).sample T))

theorem Sweep.matched (a : Sweep V₀ G h t A₀ C₁) (b : Sweep V₁ G₀ h t A₁ C₂)
    (T : RealTest h.S p₀ R₁) (e : sampleLimits T A₀ (response V₀ G h) =
        sampleLimits T A₁ (response V₁ G₀ h)) : Matched V₀ G V₁ G₀ h t d₀ := by
  intro m p f
  have z : curve A₀ m = curve A₁ m := by
    by_cases w : m = 1
    · rw [w,Nat.cast_one,a.start,b.start]
    exact congrFun (congrArg Prod.fst e) ⟨⟨m,f⟩,by change 1 < m;omega⟩
  have y := congrArg T.decode (congrFun (congrArg Prod.snd e) ⟨⟨m,f⟩,p⟩)
  have x := b.copies m p
  have g := a.copies m p
  change T.decode (components T (mixture h.S (response V₀ G h (curve A₀ m)))) =
    T.decode (components T (mixture h.S (response V₁ G₀ h (curve A₁ m)))) at y
  rw [show T.decode (components T _) = _ from T.exact _ g.prob,
    show T.decode (components T _) = _ from T.exact _ x.prob] at y
  refine ⟨_,_,g,?_⟩
  rw [y,z]
  exact x

#print axioms Reading.sample
#print axioms Sweep.samples
#print axioms Sweep.matched

end YMCS.Marked.Corner.Clover
