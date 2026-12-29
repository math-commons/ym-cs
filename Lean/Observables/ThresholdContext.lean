import ThresholdAll

/-!
# A common spacing schedule and the set of all bounded aspect limits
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

structure Refinement (V : Ultrafilter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (d k : ℕ) (q : Fin n → ℝ) : Prop where
  least : Least l d
  fine : Tendsto (fun i => (G i).a) (↑V) (𝓝 0)
  rank : FixedRank (↑V) G l k
  prob : Probability q
  frozen : Converges (↑V) (firstVolume l G) (mixture h.S q)

def Occurs (V : Ultrafilter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (D : ℝ) (q : Fin n → ℝ) :=
  ∃ H T, Scale (↑V) H T ∧ (∀ᶠ i in (V:Filter α), (H i).a = (G i).a) ∧ Reading (↑V) H h D q

theorem refine_law (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Least l d₀) (b : ↑V₀ ≤ φ) :
    ∃ k q, 0 < k ∧ k ≤ d₀ ∧ Refinement V₀ G h d₀ k q := by
  obtain ⟨k,q,p,_,u,w,_,y⟩ := Frozen.classify h v b
  obtain ⟨j,_,e,t⟩ := Frozen.rank_on ((a d₀).mpr le_rfl) v b
  exact ⟨k,q,p,(u.unique t).le.trans e,a,v.mono_left b,u,w,y⟩

lemma Occurs.prob (a : Occurs V₀ G h D₁ q) : Probability q := by
  obtain ⟨_,_,_,_,x⟩ := a
  exact x.prob

lemma Occurs.compare (a : Occurs V₀ G h D₁ q) (b : Occurs V₀ G h D₂ q₁) :
    Loss D₁ D₂ q q₁ ∨ Loss D₂ D₁ q₁ q := by
  obtain ⟨_,_,v,e,x⟩ := a
  obtain ⟨_,_,w,u,y⟩ := b
  exact losses v w ((e.and u).mono fun _ p => p.2.trans p.1.symm) x y

lemma Occurs.unique (a : Occurs V₀ G h D₁ q) (b : Occurs V₀ G h D₁ q₁) : q = q₁ := by
  rcases a.compare b with p|p
  · exact p.same rfl
  exact (p.same rfl).symm

lemma Occurs.loss (a : Occurs V₀ G h D₁ q) (b : Occurs V₀ G h D₂ q₁) (e : D₂ ≤ D₁) :
    Loss D₁ D₂ q q₁ := by
  rcases e.eq_or_lt with t|t
  · subst D₂
    rw [a.unique b]
    obtain ⟨_,_,_,_,y⟩ := b
    exact ⟨y.prob,y.prob,y.lower,fun _ => le_rfl⟩
  exact (a.compare b).resolve_right fun y => t.not_ge y.cost

#print axioms refine_law
#print axioms Occurs.prob
#print axioms Occurs.compare
#print axioms Occurs.unique
#print axioms Occurs.loss

end YMCS.Marked.Corner.Clover
