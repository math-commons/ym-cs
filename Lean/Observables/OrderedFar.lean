import OrderedReference

/-!
# Dominance when the two physical scales have unbounded ratio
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

lemma sized_window (a : Scale φ G T₀) (p : Domain l d₀ σ) :
    ∃ K : ℕ, Window φ G T₀ (fun i => K*T₀ i) (stretch d₀ σ) := by
  obtain ⟨K,t⟩ := a.comparable
  refine ⟨K,comparable (K:=(K:ℝ)) p a.spacing a.diverge ?_ ?_⟩
  · filter_upwards [t] with i h j
    exact ⟨(Nat.le_mul_of_pos_left _ two_pos).trans (h j).1,(h j).2⟩
  filter_upwards [a.live] with i w
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast w.ne' : (T₀ i:ℝ) ≠ 0)]

theorem Outgrows.sector (u : Outgrows (↑V₀) T₀ T₁) (a : Scale (↑V₀) G T₀)
    (b : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a)
    (x : Reading (↑V₀) G h D₁ q) (y : Reading (↑V₀) H₁ h D₂ q₁) :
    ∀ i, D₂*q₁ i ≤ D₁*q i := by
  obtain ⟨_,_,_,p⟩ := domain h.scalar
  obtain ⟨s,t⟩ := y.center a b e
  obtain ⟨K,w⟩ := sized_window a p
  obtain ⟨_,q,_⟩ := s.window p
  have g : Distant (↑V₀) G (fun i => replaceRef (G i) (H₁ i)) h D₁ D₂ _ q₁ :=
    ⟨inferInstance,⟨_,_,_,_,_,_,w,q,p,(u K).mono fun _ h => h.le⟩,
      .of_forall fun _ => rfl,.of_forall fun _ => rfl,x,t⟩
  exact g.sector

lemma Outgrows.volume (u : Outgrows φ T₀ T₁) (a : Scale φ G T₀) (b : Scale φ H₁ T₁) :
    ∀ᶠ i in φ, volumeAt (G i) < volumeAt (H₁ i) := by
  obtain ⟨K,x⟩ := a.comparable
  obtain ⟨_,y⟩ := b.comparable
  filter_upwards [u K,x,y] with i c d e
  have v (j) : number (G i) j < number (H₁ i) j :=
    ((d j).2.trans_lt c).trans_le ((Nat.le_mul_of_pos_left _ two_pos).trans (e j).1)
  have m (j) : 0 < number (H₁ i) j := ((H₁ i).sides j).pos
  unfold Crossover.volumeAt
  exact_mod_cast Nat.mul_lt_mul_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le (v 2) (v 0).le (m 0)) (v 1).le (m 1)

#print axioms sized_window
#print axioms Outgrows.sector
#print axioms Outgrows.volume

end YMCS.Marked.Corner.Clover
