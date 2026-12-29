import PulseSplice
/-!
# A single conjugated rotation in the spin channel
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {G X : Type} [Group G] [Group X] {n : ℕ} [DecidableEq I] [DecidableEq J]

def kick (r a : G) (v : Rows G n) : Rows G n :=
  fun i => if i = 0 then a⁻¹*(r*(a*v i)) else v i

def joined (D : X × G → Matrix I J ℂ) (S : Mat I) (x : Rows X n) (h : Rows G n)
    (g : G) (M : X → Mat J) :=
  trace (Bridge.product (fun i => (D (x (finRotate _ i),updated h g i))ᴴ *
    (if i = 0 then S else 1) * (D (x i,h i) * M (x i))))

lemma joined_eq (D : X × G → Matrix I J ℂ) (S : Mat I) (x : Rows X n) (h : Rows G n)
    (g : G) {M : X → Mat J} (p : ∀ y, (M y).PosSemidef) :
    trace (circle 1 (up X G) (dress D M) g (fun i => (x i,h i)) * S) =
      joined D S x h g M := by
  have w (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [joined,splice,circle]
  simp only [w,finRotate_last,next_shift,last_shift,dress_panel D p,one_mul,
    Matrix.mul_one,Matrix.mul_assoc]

#print axioms joined_eq

end Pulse
end YMCS.Torus.WilsonLoop.Time
