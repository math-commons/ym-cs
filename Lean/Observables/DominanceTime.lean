import DominanceSelected

/-!
# Separate opposite clusters in time before varying either spatial offset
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

def Controlled (h : Model l r n F ψ R₀) (q : Fin n → ℝ) (k : ℕ) (x : E) :=
  (k:ℝ)*‖h.prepare q x‖^2 ≤ (r:ℝ)*‖x‖^2

lemma controlled_limit [φ.NeBot] {A : α → E} {y : E}
    (h : Model l r n F ψ R₀) (p : Tendsto A φ (𝓝 y))
    (u : ∀ᶠ i in φ, Controlled h q k (A i)) : Controlled h q k y :=
  le_of_tendsto_of_tendsto
    (((((h.prepare q).continuous.tendsto _).comp p).norm.pow 2).const_mul (k:ℝ))
    ((p.norm.pow 2).const_mul (r:ℝ)) u

lemma Batch.Future.advance (p : B.Future) (h : Model l r n F ψ R₀) (j : ℕ) :
    (B.slide (axis 2 j)).vector ψ = F.T j (B.vector ψ) := by
  simp only [vector,slide,map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [liftWord,dif_pos (shift_upper (p.upper i) (axis_nn 2 (Nat.cast_nonneg j) 2)),
    liftWord,dif_pos (p.upper i),h.theory.shifts.2]
  congr 2

theorem Batch.four_bound [φ.NeBot] (p : B.Positive)
    (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k) :
    Controlled h q k (B.four.part F ψ) := by
  have a := Crossing.horizontal h.scalar h.theory (B.four.vector ψ)
  have b := (Batch.octet h.scalar h.theory p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine le_of_tendsto_of_tendsto
    (((((h.prepare q).continuous.tendsto _).comp a).norm.pow 2).const_mul (k:ℝ))
    (b.const_mul (r:ℝ)) (.of_forall fun j => ?_)
  have u := Batch.selected_bound (p.slide (axis_nn 2 (Nat.cast_nonneg j))) h q₀ v y d
  unfold magnitude Batch.four at u
  rw [Batch.duo_slide _ (by decide : (0:Axis) ≠ 2),
    Batch.duo_slide _ (by decide : (1:Axis) ≠ 2),Batch.Future.advance p.four h j] at u
  exact u

#print axioms controlled_limit
#print axioms Batch.Future.advance
#print axioms Batch.four_bound

end YMCS.Marked.Corner.Clover
