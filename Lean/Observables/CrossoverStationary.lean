import CrossoverClosed

/-!
# Close the positive profiles through the three stationary projections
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
open Five.Exterior.Counts
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

variable {D₂ : ℝ}

variable {ι : Type} {η : Filter ι} {V₁ : Ultrafilter ι}
variable {c₁ : ι → ℝ → ℝ} {c₂ : ℝ → ℝ}
variable {u₁ : ι → (Fin n → ℝ) → ℝ} {u₂ : (Fin n → ℝ) → ℝ}

def InProfile (V : Ultrafilter α) (G : α → Mesh 1) (T : α → ℕ)
    (h : Model l r n F ψ R₀) (A : Fin d₀ → ℝ≥0) (x : E) : Prop :=
  Profiled V G T h A (fun q => ‖h.prepare q x‖^2)

lemma Family.vector [η.NeBot] {A : ι → E} {y : E}
    (g : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀) (p : Tendsto A η (𝓝 y))
    (u : ∀ᶠ i in η, InProfile V₀ G T₀ h A₀ (A i)) : InProfile V₀ G T₀ h A₀ y :=
  g.closed (u₁:=fun i q => ‖h.prepare q (A i)‖^2) u
    (fun q _ => (((h.prepare q).continuous.tendsto _).comp p).norm.pow 2)

theorem Family.four (g : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀)
    (p : B.Positive) : InProfile V₀ G T₀ h A₀ (B.four.part F ψ) := by
  have a := Crossing.horizontal h.scalar h.theory (B.four.vector ψ)
  refine g.vector h a (.of_forall fun j => ?_)
  have u := g.magnitude h (p.slide (axis_nn 2 (Nat.cast_nonneg j)))
  unfold Batch.magnitude Batch.four at u
  rw [Batch.duo_slide _ (by decide : (0:Axis) ≠ 2),
    Batch.duo_slide _ (by decide : (1:Axis) ≠ 2),Batch.Future.advance p.four h j] at u
  exact u
theorem Family.two (g : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀) (p : B.Positive) :
    InProfile V₀ G T₀ h A₀ (R₀ ((B.duo 0).part F ψ) (((B.duo 0).back 1).part F ψ)) := by
  have j : (B.duo 0).Future :=
    ⟨p.1.duo (p.2 0),(p.2 2).duo (by decide)⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (1:Axis) ≠ 2)
  refine g.vector h a ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have w := g.four h (p.slide (axis_nn 1 u))
  rwa [Batch.four,Batch.duo_slide _ (by decide : (0:Axis) ≠ 1)] at w

theorem Family.one (g : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀) (p : B.Positive) :
    InProfile V₀ G T₀ h A₀ (B.finalVector F ψ R₀) := by
  have j : B.Future := ⟨p.1,p.2 2⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (0:Axis) ≠ 2)
  have b := Batch.spatial h.scalar h.theory h.rep (j.back (by decide : (1:Axis) ≠ 2))
    (by decide : (0:Axis) ≠ 2)
  have w : Continuous (fun x : E × E => R₀ x.1 x.2) :=
    (R₀.continuous.comp continuous_fst).clm_apply continuous_snd
  have c := w.continuousAt.tendsto.comp (a.prodMk_nhds b)
  refine g.vector h c ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have z := g.two h (p.slide (axis_nn 0 u))
  rw [Batch.duo_back,Batch.back_slide _ (by decide : (1:Axis) ≠ 0)] at z
  exact z

#print axioms Family.vector
#print axioms Family.four
#print axioms Family.two
#print axioms Family.one

end YMCS.Marked.Corner.Clover
