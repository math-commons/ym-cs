import ThresholdInterval

/-!
# The sector mass carried by each partition value is monotone and 1-Lipschitz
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

def response (V : Ultrafilter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (D : ℝ) : Fin n → ℝ :=
  if b : ∃ u, Occurs V G h D u then b.choose else h.S.weight

def portion (V : Ultrafilter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (i : Fin n) (D : ℝ) : ℝ := D * response V G h D i

lemma Occurs.respond (b : Occurs V₀ G h D₁ q₁) : response V₀ G h D₁ = q₁ := by
  have c : ∃ u, Occurs V₀ G h D₁ u := ⟨_,b⟩
  rw [response,dif_pos c]
  exact Occurs.unique c.choose_spec b

lemma Refinement.respond (a : Refinement V₀ G h d₀ k q)
    (e : D₁ ∈ Set.Icc (k:ℝ) (d₀:ℝ)) : Occurs V₀ G h D₁ (response V₀ G h D₁) := by
  obtain ⟨_,b⟩ := a.attain e
  rwa [b.respond]

lemma Refinement.increment (a : Refinement V₀ G h d₀ k q)
    (e : D₁ ∈ Set.Icc (k:ℝ) (d₀:ℝ)) (f : D₂ ∈ Set.Icc (k:ℝ) (d₀:ℝ))
    (u : D₁ ≤ D₂) (i : Fin n) :
    portion V₀ G h i D₂ - portion V₀ G h i D₁ ∈ Set.Icc 0 (D₂-D₁) := by
  have v := (a.respond f).loss (a.respond e) u
  refine ⟨sub_nonneg.mpr (v.order i),?_⟩
  rw [← v.sum]
  exact single_le_sum (f := fun j => D₂*response V₀ G h D₂ j-D₁*response V₀ G h D₁ j)
    (fun j _ => sub_nonneg.mpr (v.order j)) (mem_univ i)

theorem Refinement.lipschitz (a : Refinement V₀ G h d₀ k q) (i : Fin n) :
    LipschitzOnWith 1 (portion V₀ G h i) (Set.Icc (k:ℝ) (d₀:ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x e y f
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total y x with u|u
  · have w := a.increment f e u i
    rw [abs_of_nonneg w.1,abs_of_nonneg (sub_nonneg.mpr u)]
    exact w.2
  have w := a.increment e f u i
  rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg w.1,abs_of_nonneg (sub_nonneg.mpr u)]
  exact w.2

theorem Refinement.continuous (a : Refinement V₀ G h d₀ k q) :
    ContinuousOn (response V₀ G h) (Set.Icc (k:ℝ) (d₀:ℝ)) := by
  rw [continuousOn_pi]
  intro i
  have v (x : ℝ) (e : x ∈ Set.Icc (k:ℝ) (d₀:ℝ)) : x ≠ 0 :=
    (zero_lt_one.trans_le ((a.respond e).loss (a.respond e) le_rfl).low).ne'
  refine ((a.lipschitz i).continuousOn.div continuousOn_id v).congr ?_
  intro x e
  change response V₀ G h x i = (x * response V₀ G h x i) / x
  exact ((eq_div_iff (v x e)).mpr (mul_comm _ _))

#print axioms Occurs.respond
#print axioms Refinement.respond
#print axioms Refinement.increment
#print axioms Refinement.lipschitz
#print axioms Refinement.continuous

end YMCS.Marked.Corner.Clover
