import DominanceJoint

/-!
# The two limiting inequalities after temporal separation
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

def Interval (h : Model l r n F ψ R₀) (q q₁ : Fin n → ℝ) (k d : ℕ) (Z : ℝ) (x : E) :=
  (k:ℝ)*‖h.prepare q x‖^2 ≤ Z*‖h.prepare q₁ x‖^2 ∧ Z*‖h.prepare q₁ x‖^2 ≤ (d:ℝ)*‖x‖^2

lemma interval_limit [φ.NeBot] {A : α → E} {y : E}
    (h : Model l r n F ψ R₀) (p : Tendsto A φ (𝓝 y))
    (u : ∀ᶠ i in φ, Interval h q q₁ k d₀ D₁ (A i)) : Interval h q q₁ k d₀ D₁ y := by
  have L := ((((h.prepare q).continuous.tendsto _).comp p).norm.pow 2).const_mul (k:ℝ)
  have M := ((((h.prepare q₁).continuous.tendsto _).comp p).norm.pow 2).const_mul D₁
  exact ⟨le_of_tendsto_of_tendsto L M (u.mono fun _ z => z.1),
    le_of_tendsto_of_tendsto M ((p.norm.pow 2).const_mul (d₀:ℝ)) (u.mono fun _ z => z.2)⟩

theorem Passage.four (g : Passage φ G h d₀ k D₁ q q₁) (p : B.Positive) :
    Interval h q q₁ k d₀ D₁ (B.four.part F ψ) := by
  have a := Crossing.horizontal h.scalar h.theory (B.four.vector ψ)
  have b := (Batch.octet h.scalar h.theory p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have L := ((((h.prepare q).continuous.tendsto _).comp a).norm.pow 2).const_mul (k:ℝ)
  have M := ((((h.prepare q₁).continuous.tendsto _).comp a).norm.pow 2).const_mul D₁
  refine ⟨le_of_tendsto_of_tendsto L M ?_,
    le_of_tendsto_of_tendsto M (b.const_mul (d₀:ℝ)) ?_⟩
  all_goals
    refine .of_forall fun j => ?_
    have u := g.magnitude (p.slide (axis_nn 2 (Nat.cast_nonneg j)))
    unfold Batch.magnitude Batch.four at u
    rw [Batch.duo_slide _ (by decide : (0:Axis) ≠ 2),
      Batch.duo_slide _ (by decide : (1:Axis) ≠ 2),Batch.Future.advance p.four h j] at u
    first | exact u.1 | exact u.2

#print axioms interval_limit
#print axioms Passage.four

end YMCS.Marked.Corner.Clover
