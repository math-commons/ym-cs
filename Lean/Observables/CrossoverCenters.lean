import CrossoverUnique

/-!
# Tie breaking of the nearest reference size changes each centered field by a vanishing constant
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

def centerObs (v w : Mesh 1) : Observation 1 1 :=
  ⟨⟨v.a,v.pos,cube w.ref,fun _ => w.ref_count,v.ref,v.ref_count,v.nearest⟩,
    fun _ => 0,fun _ _ => 0⟩

lemma center_obs (l : ℕ) (v w : Mesh 1) (p : Label) :
    Torus.reading 1 l (fun _ => p) (centerObs v w) =
      Marked.shift v.a (beta 1 v.a) l w.ref v.ref p := by
  have t : 0 < beta 1 v.a := by have := v.pos; unfold beta; positivity
  obtain ⟨_,e⟩ := Torus.positive_trace l (cube w.ref) (fun _ => w.ref_count) _ t
  exact Marked.shift_moment v.a (beta 1 v.a) l w.ref v.ref p fun y => by rw [y,Complex.zero_re] at e;exact lt_irrefl _ e

lemma center_tracks (a : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a) :
    Tendsto (fun i => centerObs (G i) (H₁ i)) φ (approach fieldNode (onCube 1)) := by
  have u := a.div_const 2
  rw [zero_div] at u
  have p : Tendsto (fun i => (G i).a * (H₁ i).ref.val) φ (𝓝 1) := by
    have y := tendsto_const_nhds (f:=φ) (x:=(1:ℝ))
    have l := y.sub u
    have h := y.add u
    rw [sub_zero] at l
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l h ?_ ?_
    all_goals
      filter_upwards [e] with i w
      have b := (H₁ i).nearest
      rw [w,abs_le] at b
      linarith
  apply tendsto_comap_iff.mpr
  refine a.prodMk_nhds (Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun _ => p) ?_)
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  simp [centerObs]
  exact tendsto_const_nhds

theorem reference_shift (a : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a) (l : ℕ) (p : Label) :
    Tendsto (fun i => Marked.shift (G i).a (beta 1 (G i).a) l (H₁ i).ref (G i).ref p)
      φ (𝓝 0) := by
  obtain ⟨S,b⟩ := (Torus.fixed_torus_limit one_pos l one_pos).2.2 1 (fun _ => p)
  have u := (b.2 _ (Marked.cube_live one_pos)).2
  have y := (u.comp (center_tracks a e)).sub
    (u.comp (center_tracks (H₁:=G) a (.of_forall fun _ => rfl)))
  rw [sub_self] at y
  refine y.congr fun i => ?_
  simp [Function.comp_apply,center_obs,Marked.shift]

#print axioms center_obs
#print axioms center_tracks
#print axioms reference_shift

end YMCS.Marked.Corner.Clover
