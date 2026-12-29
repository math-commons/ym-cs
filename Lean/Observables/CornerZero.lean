import CornerStrip

/-!
# Every attainable limit annihilates combinations in the stationary kernel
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
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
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

def Batch.sidePair (B : Batch I) (F : CommonTime.Flow E) (ψ : StateWord → E)
    (R₀ : E →L[ℂ] E →L[ℂ] E) := R₀ (B.part F ψ) ((B.back 0).part F ψ)

variable [φ.NeBot]

theorem Batch.Attains.one (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (h : B.Attains φ G l z) (g : Growing φ G) (p : B.Positive) :
    ‖z‖^8 ≤ ‖R₀ (B.sidePair F ψ R₀) ((B.back 1).sidePair F ψ R₀)‖^2 * scaleCost r := by
  have j : B.Future := ⟨p.1,p.2 2⟩
  have a := Batch.spatial s t e j (by decide : (0:Axis) ≠ 2)
  have b := Batch.spatial s t e (j.back (by decide : (1:Axis) ≠ 2)) (by decide : (0:Axis) ≠ 2)
  have w : Continuous (fun x : E × E => R₀ x.1 x.2) :=
    (R₀.continuous.comp continuous_fst).clm_apply continuous_snd
  have c := w.continuousAt.tendsto.comp (a.prodMk_nhds b)
  refine ge_of_tendsto ((c.norm.pow 2).mul_const (scaleCost r)) ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have y := (h.slide g (axis 0 T)).two s t e g (p.slide (axis_nn 0 u))
  rw [Batch.duo_back,Batch.back_slide _ (by decide : (1:Axis) ≠ 0)] at y
  exact y

theorem Batch.Attains.zero (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (h : B.Attains φ G l z) (g : Growing φ G) (p : B.Positive) (a : B.part F ψ = 0) :
    z = 0 := by
  have u := h.one s t e g p
  rw [sidePair,a,map_zero,_root_.zero_apply,map_zero,
    _root_.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at u
  by_contra v
  exact (pow_pos (norm_pos_iff.mpr v) 8).not_ge u

#print axioms Batch.Attains.one
#print axioms Batch.Attains.zero

end YMCS.Marked.Corner.Clover
