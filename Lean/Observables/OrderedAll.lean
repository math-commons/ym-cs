import OrderedFar

/-!
# Sector masses at one spacing are ordered by total volume across all bounded aspect paths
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

lemma volume_pos (w : Mesh 1) : 0 < volumeAt w := by
  have a : 0 < number w 2 := (w.sides 2).pos
  have b : 0 < number w 0 := (w.sides 0).pos
  have c : 0 < number w 1 := (w.sides 1).pos
  unfold Crossover.volumeAt
  positivity

theorem ComparableMeshes.ordered (u : ComparableMeshes (↑V₀) G H₁ T₀)
    (a : Reading (↑V₀) G h D₁ q) (b : Reading (↑V₀) H₁ h D₂ q₁)
    (v : ∀ᶠ i in (V₀:Filter α), volumeAt (G i) ≤ volumeAt (H₁ i)) :
    ∀ i, D₂*q₁ i ≤ D₁*q i := by
  obtain ⟨_,_,_,p⟩ := domain h.scalar
  obtain ⟨_,y⟩ := Family.build u.1 p
  obtain ⟨z,e⟩ := u.peer
  obtain ⟨_,c,w⟩ := y.law h u.1.self
  obtain ⟨_,d,t⟩ := y.law h e
  obtain ⟨_,k⟩ := y.table h
  have r : 1 ≤ z := ge_of_tendsto e.2.2
    (v.mono fun i b => (one_le_div (volume_pos _)).mpr b)
  intro i
  rw [a.select w,b.select t,tendsto_nhds_unique a.partition (y.limits _ _ u.1.self).2,
    tendsto_nhds_unique b.partition (y.limits _ _ e).2,k.price _ _ c,k.price _ _ d]
  exact k.nonincreasing y i r

theorem ordered_masses (g : Scale (↑V₀) G T₀) (w : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a)
    (a : Reading (↑V₀) G h D₁ q) (b : Reading (↑V₀) H₁ h D₂ q₁)
    (v : ∀ᶠ i in (V₀:Filter α), volumeAt (G i) ≤ volumeAt (H₁ i)) :
    ∀ i, D₂*q₁ i ≤ D₁*q i := by
  rcases relative_cases g w e with c|c|⟨_,c⟩
  · exact c.sector g w e a b
  · obtain ⟨_,i,j⟩ := (v.and (c.volume w g)).exists
    exact (i.not_gt j).elim
  exact c.ordered a b v

theorem ordered_bulk (g : Scale (↑V₀) G T₀) (w : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a)
    (a : Reading (↑V₀) G h D₁ q) (b : Reading (↑V₀) H₁ h D₂ q₁)
    (v : ∀ᶠ i in (V₀:Filter α), volumeAt (G i) ≤ volumeAt (H₁ i)) : D₂ ≤ D₁ := by
  simpa only [paid_sum a.prob,paid_sum b.prob] using
    sum_le_sum (s:=univ) (fun i _ => ordered_masses g w e a b v i)

#print axioms volume_pos
#print axioms ComparableMeshes.ordered
#print axioms ordered_masses
#print axioms ordered_bulk

end YMCS.Marked.Corner.Clover
