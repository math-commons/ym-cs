import CalibrationDevice

/-!
# One family of calibrations predicts every separated moving clover reading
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

theorem Predictor.approximate (P : Predictor d₀ T₂)
    (g : Scale φ H₁ T₀) (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a)
    (a : Periodic.Agrees φ (regulator l H₁) J₀ x₀) {Y : α → ℝ}
    (y : Tendsto (fun i => Y i - bulkWeight l (H₁ i)) φ (𝓝 0))
    {δ : α → Calibration d₀ p₀} (v : Tendsto δ φ (𝓝 0)) :
    Tendsto (fun i => J₀ i - mixture h.S (P.estimate (G i) (Y i) (δ i)) x₀) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V w
  obtain ⟨_,_,_,_,b⟩ := refine_law h (g.spacing.congr' e) P.least w
  obtain ⟨Z,p,r⟩ := read_scale (g.refine w) h
  have x : Occurs V G h Z p := ⟨_,_,g.refine w,e.filter_mono w,r⟩
  have t := (y.mono_left w).add r.partition
  simp only [sub_add_cancel,zero_add] at t
  have z := P.limit b x t (v.mono_left w)
  simpa only [sub_self] using
    ((a.refine w).read r.hierarchy).sub (Periodic.mixture_tends z h.S x₀)

theorem Predictor.follows (P : Predictor d₀ T₂) (g : Scale φ G T₀)
    (a : Periodic.Agrees φ (regulator l G) J₀ x₀) :
    Tendsto (fun i => J₀ i - mixture h.S (P.forecast (G i)) x₀) φ (𝓝 0) :=
  P.approximate (G:=G) g (.of_forall fun _ => rfl) a
    (by simp only [sub_self];exact tendsto_const_nhds) tendsto_const_nhds

theorem Predictor.moving (P : Predictor d₀ T₂)
    (g : Scale φ (fun i => (O i).grid) T₀)
    (t : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    {p : Fin m → Label} (b : Upper (InfiniteBox.shift ⟨p,ξ⟩ u)) :
    Tendsto (fun i => Torus.reading 1 l p (O i) -
      mixture h.S (P.forecast (O i).grid) ⟨_,_,b⟩) φ (𝓝 0) :=
  P.follows g (Periodic.joint h (grows_of_scale g) t b)

theorem rational_predictor (h : Model l r n F ψ R₀) (a : Least l d₀) :
    ∃ (Q : Fin n → Mass.Trial) (j : Fin n) (T : RealTest h.S j (Mass.word ∘ Q)),
       Nonempty (Predictor d₀ T) := by
  obtain ⟨Q,j,⟨T⟩⟩ := Periodic.real_rational h
  exact ⟨Q,j,T,predictor_exists a T⟩

#print axioms Predictor.approximate
#print axioms Predictor.follows
#print axioms Predictor.moving
#print axioms rational_predictor

end YMCS.Marked.Corner.Clover
