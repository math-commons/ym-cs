import OrderedTime

/-!
# Monotonicity of the mass carried by each sector across distant scales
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

theorem Distant.two (g : Distant φ G H₁ h D₁ D₂ q q₁) (p : B.Positive) :
    Weighed h q q₁ D₁ D₂ (R₀ ((B.duo 0).part F ψ) (((B.duo 0).back 1).part F ψ)) := by
  have j : (B.duo 0).Future :=
    ⟨p.1.duo (p.2 0),(p.2 2).duo (by decide)⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (1:Axis) ≠ 2)
  refine weighed_limit h a ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have w := g.four (p.slide (axis_nn 1 u))
  rwa [Batch.four,Batch.duo_slide _ (by decide : (0:Axis) ≠ 1)] at w

theorem Distant.one (g : Distant φ G H₁ h D₁ D₂ q q₁) (p : B.Positive) :
    Weighed h q q₁ D₁ D₂ (B.finalVector F ψ R₀) := by
  have j : B.Future := ⟨p.1,p.2 2⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (0:Axis) ≠ 2)
  have b := Batch.spatial h.scalar h.theory h.rep (j.back (by decide : (1:Axis) ≠ 2))
    (by decide : (0:Axis) ≠ 2)
  have w : Continuous (fun x : E × E => R₀ x.1 x.2) :=
    (R₀.continuous.comp continuous_fst).clm_apply continuous_snd
  have c := w.continuousAt.tendsto.comp (a.prodMk_nhds b)
  refine weighed_limit h c ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have z := g.two (p.slide (axis_nn 0 u))
  rw [Batch.duo_back,Batch.back_slide _ (by decide : (1:Axis) ≠ 0)] at z
  exact z



lemma bulk_one (w : Mesh 1) (l : ℕ) : 1 ≤ bulkWeight l w :=
  Real.one_le_exp_iff.mpr (excess_nonneg (Stencil.beta_pos w).le _
    (w.counts 2) (w.counts 0) (w.counts 1))

lemma Reading.lower [φ.NeBot] (b : Reading φ G h D₁ q) : 1 ≤ D₁ :=
  ge_of_tendsto b.partition (.of_forall fun _ => bulk_one _ _)

theorem Distant.sector (g : Distant φ G H₁ h D₁ D₂ q q₁) (i : Fin n) :
    D₂*q₁ i ≤ D₁*q i := by
  haveI := g.live
  by_cases a : q₁ i = 0
  · rw [a,mul_zero]
    exact mul_nonneg (zero_le_one.trans g.small.lower) (g.small.prob.1 i)
  obtain ⟨_,B,p,e,u⟩ := joint_witness h g.grows.2 g.large.hierarchy i
  have w := live_vector h g.grows.2 p u (Complex.ofReal_ne_zero.mpr a)
  have v := Batch.final_in h e
  have t := g.one p
  rw [Weighed,confined_norm h g.large.prob v,confined_norm h g.small.prob v,
    ← mul_assoc,← mul_assoc D₁,← mul_div_assoc,← mul_div_assoc D₁] at t
  exact (div_le_div_iff_of_pos_right (h.S.weight_pos _)).mp (le_of_mul_le_mul_right t
    (pow_pos (norm_pos_iff.mpr w) 2))

theorem Distant.total (g : Distant φ G H₁ h D₁ D₂ q q₁) : D₂ ≤ D₁ := by
  simpa only [paid_sum g.large.prob,paid_sum g.small.prob] using
    sum_le_sum (s:=univ) (fun i _ => g.sector i)

#print axioms Distant.two
#print axioms Distant.one
#print axioms bulk_one
#print axioms Reading.lower
#print axioms Distant.sector
#print axioms Distant.total

end YMCS.Marked.Corner.Clover
