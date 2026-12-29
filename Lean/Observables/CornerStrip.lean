import CornerAttain

/-!
# Remove the time offset and one spatial offset from the comparison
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

variable [φ.NeBot]

theorem Batch.Attains.four (s : Scalar l r) (t : Theory l F ψ)
    (h : B.Attains φ G l z) (g : Growing φ G) (p : B.Positive) :
    ‖z‖^8 ≤ ‖B.four.part F ψ‖^2 * scaleCost r := by
  refine ge_of_tendsto ((Batch.octet s t p).mul_const (scaleCost r)) ?_
  filter_upwards [eventually_ge_atTop 0] with T a
  obtain ⟨_,j,v⟩ := h.slide g (axis 2 T)
  exact j.bound g (p.slide (axis_nn 2 a)) s v

theorem Batch.Attains.two (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (h : B.Attains φ G l z) (g : Growing φ G) (p : B.Positive) :
    ‖z‖^8 ≤ ‖R₀ ((B.duo 0).part F ψ) (((B.duo 0).back 1).part F ψ)‖^2 * scaleCost r := by
  have j : (B.duo 0).Future :=
    ⟨p.1.duo (p.2 0),(p.2 2).duo (by decide)⟩
  have a := Batch.spatial s t e j (by decide : (1:Axis) ≠ 2)
  refine ge_of_tendsto ((a.norm.pow 2).mul_const (scaleCost r)) ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have y := (h.slide g (axis 1 T)).four s t g (p.slide (axis_nn 1 u))
  rwa [Batch.four,Batch.duo_slide _ (by decide : (0:Axis) ≠ 1)] at y

#print axioms Batch.Attains.four
#print axioms Batch.Attains.two

end YMCS.Marked.Corner.Clover
