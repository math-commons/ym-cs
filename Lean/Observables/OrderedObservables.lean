import OrderedDiameter

/-!
# A partition bound for arbitrary observables approaching the same clover word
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

lemma paired_diameter (g : Scale (↑V₀) G T₀) (w : Scale (↑V₀) H₁ T₁)
    (e : ∀ᶠ i in (V₀:Filter α), (H₁ i).a = (G i).a)
    (a : Reading (↑V₀) G h D₁ q) (b : Reading (↑V₀) H₁ h D₂ q₁)
    (d : Diameter h.S x₀ C₀) :
    max D₁ D₂ * ‖mixture h.S q x₀ - mixture h.S q₁ x₀‖ ≤ |D₁-D₂| * C₀ := by
  rcases losses g w e a b with v|v
  · rw [max_eq_left v.cost,abs_of_nonneg (sub_nonneg.mpr v.cost)]
    exact v.diameter d
  rw [max_eq_right v.cost,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr v.cost),norm_sub_rev]
  exact v.diameter d

theorem reading_control (g : Scale φ G T₀) (w : Scale φ H₁ T₁)
    (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a)
    (a : Periodic.Agrees φ (regulator l G) J₀ x₀)
    (b : Periodic.Agrees φ (regulator l H₁) J₁ x₀)
    (h : Model l r n F ψ R₀) (d : Diameter h.S x₀ C₀) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ i in φ, max (bulkWeight l (G i)) (bulkWeight l (H₁ i)) * ‖J₀ i - J₁ i‖ <
      |bulkWeight l (G i) - bulkWeight l (H₁ i)| * C₀ + ε := by
  apply Frozen.eventual_of_ultra
  intro V v
  obtain ⟨_,_,u⟩ := read_scale (g.refine v) h
  obtain ⟨_,_,t⟩ := read_scale (w.refine v) h
  have y := (a.refine v).read u.hierarchy
  have z := (b.refine v).read t.hierarchy
  have f := paired_diameter (g.refine v) (w.refine v) (e.filter_mono v) u t d
  exact ((u.partition.max t.partition).mul (y.sub z).norm).eventually_lt
    (((u.partition.sub t.partition).abs.mul_const C₀).add_const ε)
    (lt_add_of_le_of_pos f p)

theorem reading_match (g : Scale φ G T₀) (w : Scale φ H₁ T₁)
    (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a)
    (a : Periodic.Agrees φ (regulator l G) J₀ x₀)
    (b : Periodic.Agrees φ (regulator l H₁) J₁ x₀)
    (h : Model l r n F ψ R₀)
    (d : Tendsto (fun i => bulkWeight l (G i) - bulkWeight l (H₁ i)) φ (𝓝 0)) :
    Tendsto (fun i => J₀ i - J₁ i) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨D,q,u⟩ := read_scale (g.refine v) h
  obtain ⟨W,p,t⟩ := read_scale (w.refine v) h
  have c := sub_eq_zero.mp (tendsto_nhds_unique (u.partition.sub t.partition) (d.mono_left v))
  have r : q = p := by
    rcases losses (g.refine v) (w.refine v) (e.filter_mono v) u t with j|j
    · exact j.same c
    exact (j.same c.symm).symm
  simpa only [r,sub_self] using
    ((a.refine v).read u.hierarchy).sub ((b.refine v).read t.hierarchy)

#print axioms paired_diameter
#print axioms reading_control
#print axioms reading_match

end YMCS.Marked.Corner.Clover
