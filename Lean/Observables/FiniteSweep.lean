import FiniteRows

/-!
# Realization of the marked curve on the actual threshold cubes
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

def thresholdBox (l : ℕ) (G : α → Mesh 1) (j : ℕ) := cubesAt G (clocks l (middle j) G)

def replicateBox (l : ℕ) (G : α → Mesh 1) (j : ℕ) (pm : 0 < m) :=
  fun i => longer (thresholdBox l G j i) pm

structure Sweep (V : Ultrafilter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (j : ℕ) (A : Fin d₀ → ℝ≥0) (c : Fin n → ℝ → ℝ) : Prop extends TraceArc V G h A c where
  start : curve A 1 = middle j
  full : CompleteRows h.S A c
  copies : ∀ m : ℕ, ∀ pm : 0 < m, Reading (↑V) (replicateBox l G j pm) h
    (curve A m) (response V G h (curve A m))

theorem Refinement.sweep (a : Refinement V₀ G h d₀ k q) (p : k ≤ t) (u : t < d₀) :
    ∃ (A : Fin d₀ → ℝ≥0), ∃ c, Sweep V₀ G h t A c := by
  obtain ⟨b,e⟩ := middle_in p u
  have s := cube_scale a.fine (clock_late a.least a.fine a.rank b e)
  obtain ⟨_,y⟩ := a.least.domain
  obtain ⟨A,f⟩ := Family.build s y
  obtain ⟨c,v⟩ := f.allocate h a.rank a.prob a.frozen
  have w := v.accounts _ s
  have x : ∀ᶠ i in (V₀:Filter α), (thresholdBox l G t i).a = (G i).a :=
    Eventually.of_forall fun _ => rfl
  refine ⟨A,c,w.arc f x,tendsto_nhds_unique (f.limits _ _ s.self).2
    (clock_value a.least a.fine a.rank b e),v.complete,?_⟩
  intro m pm
  exact (w.locate f x s (s.longer pm)).1

lemma Sweep.one_less (a : Sweep V₀ G h t A₀ C₁) (b : Sweep V₁ G₀ h t A₁ C₂)
    (p : ∀ m : ℕ, 1 < m → m < d₀ → curve A₀ m = curve A₁ m) :
    curve A₀ = curve A₁ := by
  refine finite_curve a.list b.list a.size fun m u v => ?_
  by_cases e : m = 1
  · rw [e,Nat.cast_one,a.start,b.start]
  exact p m (by omega) v

#print axioms Refinement.sweep
#print axioms Sweep.one_less

end YMCS.Marked.Corner.Clover
