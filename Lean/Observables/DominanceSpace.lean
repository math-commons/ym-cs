import DominanceTime

/-!
# Keep both rank factors through the two spatial product limits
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

theorem Batch.second_bound [φ.NeBot] (p : B.Positive)
    (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k) :
    Controlled h q k (R₀ ((B.duo 0).part F ψ) (((B.duo 0).back 1).part F ψ)) := by
  have j : (B.duo 0).Future :=
    ⟨p.1.duo (p.2 0),(p.2 2).duo (by decide)⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (1:Axis) ≠ 2)
  refine controlled_limit h a ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have w := Batch.four_bound (p.slide (axis_nn 1 u)) h q₀ v y d
  rwa [Batch.four,Batch.duo_slide _ (by decide : (0:Axis) ≠ 1)] at w

def Batch.finalVector (B : Batch I) (F : CommonTime.Flow E) (ψ : StateWord → E)
    (R₀ : E →L[ℂ] E →L[ℂ] E) :=
  R₀ (B.sidePair F ψ R₀) ((B.back 1).sidePair F ψ R₀)

theorem Batch.first_bound [φ.NeBot] (p : B.Positive)
    (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k) :
    Controlled h q k (B.finalVector F ψ R₀) := by
  have j : B.Future := ⟨p.1,p.2 2⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (0:Axis) ≠ 2)
  have b := Batch.spatial h.scalar h.theory h.rep (j.back (by decide : (1:Axis) ≠ 2))
    (by decide : (0:Axis) ≠ 2)
  have w : Continuous (fun x : E × E => R₀ x.1 x.2) :=
    (R₀.continuous.comp continuous_fst).clm_apply continuous_snd
  have c := w.continuousAt.tendsto.comp (a.prodMk_nhds b)
  refine controlled_limit h c ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have z := Batch.second_bound (p.slide (axis_nn 0 u)) h q₀ v y d
  rw [Batch.duo_back,Batch.back_slide _ (by decide : (1:Axis) ≠ 0)] at z
  exact z

#print axioms Batch.second_bound
#print axioms Batch.first_bound

end YMCS.Marked.Corner.Clover
