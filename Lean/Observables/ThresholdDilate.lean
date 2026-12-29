import ThresholdContinuity

/-!
# The same response describes all finite dilations of each realization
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

lemma Amplitudes.locate (b : Amplitudes V₀ H₁ T₀ h A₀ C₁)
    (a : Family V₀ H₁ l T₀ d₀ σ A₀) (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a)
    (s : Scale (↑V₀) H₁ T₁) (u : Peer (↑V₀) H₁ W₀ T₁ C₀) :
    Reading (↑V₀) W₀ h (curve A₀ C₀) (response V₀ G h (curve A₀ C₀)) ∧
      ∀ i, portion V₀ G h i (curve A₀ C₀) = series (bases A₀) (C₁ i) C₀ := by
  have w := a.rescale s
  obtain ⟨p,y,f⟩ := w.law h u
  have t : Reading (↑V₀) W₀ h (curve A₀ C₀) p := ⟨y.prob,(w.limits _ _ u).2,f⟩
  have g : Occurs V₀ G h (curve A₀ C₀) p :=
    ⟨_,_,u.1,(u.2.1.and e).mono fun _ x => x.1.trans x.2,t⟩
  unfold portion
  rw [g.respond]
  exact ⟨t,(b.rescale a s).price _ _ y⟩

structure TraceArc (V : Ultrafilter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (A : Fin d₀ → ℝ≥0) (c : Fin n → ℝ → ℝ) : Prop where
  size : 0 < d₀
  list : ListBound A
  hit : ∀ z, 0 < z → Occurs V G h (curve A z) (response V G h (curve A z))
  values : ∀ z, 0 < z → ∀ i, portion V G h i (curve A z) = series (bases A) (c i) z

theorem Amplitudes.arc (b : Amplitudes V₀ H₁ T₀ h A₀ C₁)
    (a : Family V₀ H₁ l T₀ d₀ σ A₀) (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a) :
    TraceArc V₀ G h A₀ C₁ := by
  refine ⟨a.domain.rank,a.list,fun z p => ?_,fun z p =>
    (b.locate a e (a.scale.inset p) (a.scale.target p)).2⟩
  have u := a.scale.target p
  exact ⟨_,_,u.1,(u.2.1.and e).mono fun _ x => x.1.trans x.2,
    (b.locate a e (a.scale.inset p) u).1⟩

theorem Refinement.arc (a : Refinement V₀ G h d₀ k q)
    (u : D₁ ∈ Set.Icc (k:ℝ) (d₀:ℝ)) :
    ∃ (A : Fin d₀ → ℝ≥0), ∃ c, TraceArc V₀ G h A c ∧ curve A 1 = D₁ := by
  obtain ⟨H,T,s,e,t⟩ := a.respond u
  obtain ⟨_,p⟩ := a.least.domain
  obtain ⟨A,g⟩ := Family.build s p
  obtain ⟨c,b⟩ := g.table h
  exact ⟨A,c,b.arc g e,tendsto_nhds_unique (g.limits _ _ s.self).2 t.partition⟩

#print axioms Amplitudes.locate
#print axioms Amplitudes.arc
#print axioms Refinement.arc

end YMCS.Marked.Corner.Clover
