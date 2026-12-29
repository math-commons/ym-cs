import TorusMarkUniform
import CellCoordinates
/-! Equality of the two spatial links on one slice suffices for equality of the normal clover. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Bridge Bridge.Plane
variable {U V : Field N} {t : ZMod (N 2).val} {x : Site N}

def EqualOnPlane (U V : Field N) (t : ZMod (N 2).val) :=
  ∀ x : Site N, x 2 = t → ∀ i : Axis, i ≠ 2 → U (x,i) = V (x,i)

lemma equal_plane {s : Fin (n+1)} (e : (N 2).val = n+1)
    (h : Plane.links e U s = Plane.links e V s) : EqualOnPlane U V (Plane.clock e s) := by
  intro x z i q
  have r : Plane.point e ((x 0,x 1),s) = x := by
    funext a
    fin_cases a
    · rfl
    · rfl
    exact z.symm
  have m (a : Fin 2) : U (x,a.castSucc) = V (x,a.castSucc) := by
    have y := congrFun h ((x 0,x 1),a)
    change U (Plane.point e ((x 0,x 1),s),a.castSucc) =
      V (Plane.point e ((x 0,x 1),s),a.castSucc) at y
    rwa [r] at y
  fin_cases i
  · exact m 0
  · exact m 1
  exact (q rfl).elim

lemma back_at (u : x 2 = t) {i : Axis} (a : i ≠ 2) (s : Bool) : back x i s 2 = t := by
  cases s <;> simp [back,Pi.single_eq_of_ne a.symm,u]

lemma step_at (u : x 2 = t) {i : Axis} (a : i ≠ 2) : Torus.step x i 2 = t := by
  simp [Torus.step,Pi.single_eq_of_ne a.symm,u]

lemma normal_leaf (e : EqualOnPlane U V t) (u : x 2 = t) (s w : Bool) :
    leaf U x 0 1 s w = leaf V x 0 1 s w := by
  have i : (0 : Axis) ≠ 2 := by decide
  have j : (1 : Axis) ≠ 2 := by decide
  have b := back_at u j w
  have c := back_at b i s
  simp only [leaf,face,path,e _ b _ j,e _ c _ i,e _ c _ j,
    e _ (step_at c i) _ j,e _ (step_at c j) _ i]

end YMCS.Marked.Stencil
end
