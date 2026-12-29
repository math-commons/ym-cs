import LoopTimeChargeDress
/-!
# Closing the gauge frame at the final bond of the time circle
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group X] [Group G] {n : ℕ} [DecidableEq I] [DecidableEq J]
    {M : X → Mat J} (D : X × G → Matrix I J ℂ)
    (S : Mat I) (x : Fin (n+1) → X) (h : Fin (n+1) → G) (g : G)

def updated {r : ℕ} (h : Fin (r+1) → G) (g : G) (i : Fin (r+1)) :=
  h i * between h g i

lemma next_shift (i : Fin n) : updated h g i.castSucc = h i.succ := by
  rw [updated,between_edge,mul_inv_cancel_left]

lemma last_shift : updated h g (Fin.last n) = g*h 0 := by
  rw [updated,between_end,mul_inv_cancel_left]

def spun (M : X → Mat J) :=
  trace (Bridge.product (fun i => (D (x (finRotate _ i),updated h g i))ᴴ *
    S * (D (x i,h i) * M (x i))))

lemma circle_spun (p : ∀ y, (M y).PosSemidef) :
    trace (circle S (up X G) (dress D M) g (fun i => (x i,h i))) = spun D S x h g M := by
  have w (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [spun,close,circle]
  simp only [w,finRotate_last,next_shift,last_shift,dress_panel D p,one_mul]

end Charge

#print axioms Charge.next_shift
#print axioms Charge.last_shift
#print axioms Charge.circle_spun

end YMCS.Torus.WilsonLoop.Time
