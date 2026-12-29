import ThresholdContext

/-!
# The exact closed interval and uniqueness of the selected law at every point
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

theorem Refinement.passage (a : Refinement V₀ G h d₀ k q) (c : Occurs V₀ G h D₁ q₁) :
    ∃ H T, Scale (↑V₀) H T ∧ (∀ᶠ i in (V₀:Filter α), (H i).a = (G i).a) ∧
      Passage (↑V₀) H h d₀ k D₁ q q₁ := by
  obtain ⟨H,T,s,e,y⟩ := c
  let J (i : α) := replaceRef (G i) (H i)
  have u : Scale (↑V₀) J T := by
    refine ⟨a.fine,s.diverge.congr' ?_,s.comparable⟩
    filter_upwards [e] with i b
    simp only [J,replaceRef,b]
  have t : Reading (↑V₀) J h D₁ q₁ := (y.center u s e).2
  obtain ⟨_,p⟩ := a.least.domain
  obtain ⟨_,w,_⟩ := u.window p
  exact ⟨J,T,u,.of_forall fun _ => rfl,inferInstance,⟨_,_,_,w,p⟩,a.rank,t.partition,
    a.prob,t.prob,a.frozen,t.hierarchy⟩

lemma Refinement.range (a : Refinement V₀ G h d₀ k q) (c : Occurs V₀ G h D₁ q₁) :
    D₁ ∈ Set.Icc (k:ℝ) (d₀:ℝ) := by
  obtain ⟨_,_,_,_,v⟩ := a.passage c
  exact v.range

lemma Refinement.attain (a : Refinement V₀ G h d₀ k q)
    (p : D₁ ∈ Set.Icc (k:ℝ) (d₀:ℝ)) : ∃ q₁, Occurs V₀ G h D₁ q₁ := by
  obtain ⟨T,w,y⟩ := all_thresholds a.least a.fine a.rank p.1 p.2
  have s := cube_scale a.fine w
  obtain ⟨_,q₁,b⟩ := read_scale s h
  exact ⟨q₁,_,_,s,.of_forall fun _ => rfl,b.prob,y,b.hierarchy⟩

theorem Refinement.interval (a : Refinement V₀ G h d₀ k q) (Z : ℝ) :
    (∃! b, Occurs V₀ G h Z b) ↔ Z ∈ Set.Icc (k:ℝ) (d₀:ℝ) := by
  constructor
  · rintro ⟨_,c,_⟩
    exact a.range c
  intro e
  obtain ⟨b,x⟩ := a.attain e
  exact ⟨b,x,fun _ v => v.unique x⟩

theorem Refinement.corners (a : Refinement V₀ G h d₀ k q) (p : k ≤ d₀) :
    Occurs V₀ G h k q ∧ Occurs V₀ G h d₀ h.S.weight := by
  have e : (k:ℝ) ≤ d₀ := by exact_mod_cast p
  obtain ⟨_,x⟩ := a.attain ⟨le_refl _,e⟩
  obtain ⟨_,y⟩ := a.attain ⟨e,le_refl _⟩
  obtain ⟨_,_,_,_,b⟩ := a.passage x
  obtain ⟨_,_,_,_,c⟩ := a.passage y
  exact ⟨b.lower rfl ▸ x,c.upper rfl ▸ y⟩

#print axioms Refinement.passage
#print axioms Refinement.range
#print axioms Refinement.attain
#print axioms Refinement.interval
#print axioms Refinement.corners

end YMCS.Marked.Corner.Clover
