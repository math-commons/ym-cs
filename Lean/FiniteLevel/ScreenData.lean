import SourceDecay
import CellCoordinates
/-!
# Arbitrary continuous insertions on transverse links at a single coordinate
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

structure Layer (N : Shape) (i : Axis) where
  atSite : Site N
  fn : Field N → ℂ
  cont : Continuous fn
  bound : ∀ U, ‖fn U‖ ≤ 1
  depends : ∀ U V : Field N, (∀ (x : Site N) (j : Axis), x i = atSite i → j ≠ i →
    U (x,j) = V (x,j)) → fn U = fn V

namespace Layer
def eval (L : List (Layer N i)) (U : Field N) := (L.map fun f => f.fn U).prod

@[simp] lemma nil (U : Field N) : eval ([] : List (Layer N i)) U = 1 := rfl

@[simp] lemma cons (F : Layer N i) (L : List (Layer N i)) (U : Field N) :
    eval (F::L) U = F.fn U * eval L U := rfl

lemma append (L K : List (Layer N i)) (U : Field N) :
    eval (L++K) U = eval L U * eval K U := by simp [eval]

lemma continuous (L : List (Layer N i)) : Continuous (eval L) := by
  induction L with
  | nil => exact continuous_const
  | cons F L ih => exact F.cont.mul ih

lemma norm_le (L : List (Layer N i)) (U : Field N) : ‖eval L U‖ ≤ 1 := by
  induction L with
  | nil => simp
  | cons F L ih =>
    rw [cons,norm_mul]
    exact mul_le_one₀ (F.bound U) (norm_nonneg _) ih

open Bridge
def ofPlane {n : ℕ} (e : (N 2).val = n+1) (t : Fin (n+1))
    (f : Plane.Links N → ℂ) (c : Continuous f) (b : ∀ X, ‖f X‖ ≤ 1) : Layer N 2 where
  atSite := Plane.point e (0,t)
  fn U := f (Plane.links e U t)
  cont := c.comp (continuous_pi fun _ => continuous_apply _)
  bound U := b _
  depends U V h := by
    apply congrArg f
    funext a
    exact h _ _ rfl ((by decide : ∀ j : Fin 2, j.castSucc ≠ 2) a.2)

#print axioms append
#print axioms continuous
#print axioms norm_le
#print axioms ofPlane
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
