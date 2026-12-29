import ModeratePressure

/-!
# A family of replicated readings forces the upper endpoint in every sector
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

lemma Echo.refine {φ' : Filter α} (u : Echo φ G U₀ l d₀ z₃) (v : φ' ≤ φ) :
    Echo φ' G U₀ l d₀ z₃ := fun m g => (u m g).mono_left v

lemma Echo.floor [φ.NeBot] (e : Echo φ G U₀ l d₀ z₃)
    (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (b : 0 < D₁) (y : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 D₁)) :
    (d₀:ℝ) ≤ D₁ := by
  obtain ⟨_,a,c⟩ := p.adequate.exists
  have v : 0 < (d₀:ℝ) := by exact_mod_cast p.rank
  have s := (y.log b.ne').add (Crossover.price_zero w)
  rw [add_zero] at s
  have j (m : ℕ) (g : 0 < m) : Real.log d₀ - Real.log d₀ / m ≤ Real.log D₁ := by
    have u := ((e 1 one_pos).log v.ne').sub (((e m g).log v.ne').div_const (m:ℝ))
    refine le_of_tendsto_of_tendsto u s ?_
    filter_upwards [w.frame a c,w.sides] with i x h
    exact window_lower x h g z₃
  have u := tendsto_const_nhds (x:=Real.log d₀) |>.sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log d₀))
  rw [sub_zero] at u
  exact (Real.log_le_log_iff v b).mp
    (le_of_tendsto u ((eventually_gt_atTop (0:ℕ)).mono j))

theorem Echo.saturates (e : Echo φ G U₀ l d₀ z₃)
    (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (h : Model l r n F ψ R₀) :
    Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 (d₀:ℝ)) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,_,_,_,_,_,b,g⟩ := window_passage w p h v
  have a := (e.refine v).floor (w.refine v) p (zero_lt_one.trans_le b) g.partition
  rw [← le_antisymm g.range.2 a]
  exact g.partition

#print axioms Echo.refine
#print axioms Echo.floor
#print axioms Echo.saturates

end YMCS.Marked.Corner.Clover
