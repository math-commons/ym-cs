import CornerWord

/-!
# A single-axis link reflection on the abstract corner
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

def mirrorSite (d : Axis) (x : Site N) := rev (Half.mirror d x)
def mirrorField (d : Axis) (A : Field N) := rotateLinks d (pull A)

lemma pointwise (d : Axis) (x : Site N) (i : Axis) :
    mirrorSite d x i = if i=d then -x i - 1 else x i := by
  by_cases c : i=d <;> simp [mirrorSite,rev,Half.mirror,c]

lemma parallel (d : Axis) (A : Field N) (x : Site N) :
    mirrorField d A (x,d) = (A (mirrorSite d x - Pi.single d 1,d))⁻¹ := by
  simp [mirrorField,rotateLinks,rolled,maybeInv,pull,rearrange,root_stays,Reversal.start,mirrorSite]

lemma across (d : Axis) (A : Field N) (x : Site N) (h : i ≠ d) :
    mirrorField d A (x,i) = A (mirrorSite d x,i) := by
  have a : start (Half.root d x i) i = mirrorSite d x := by
    rw [← advance_rev,root_step d h]
    rfl
  simp [mirrorField,rotateLinks,rolled,maybeInv,h,pull,rearrange,a]

lemma field_flip (d : Axis) (w : Mesh 1) (l : ℕ) (p : Label) (x : Site N) (A : Field N) :
    conj (Q w.a (beta 1 w.a) l w.ref p x (mirrorField d A)) =
      parity d p * Q w.a (beta 1 w.a) l w.ref p (mirrorSite d x) A := by
  have h : Torus.center (beta 1 w.a) l w.ref p =
      parity d p * Torus.center (beta 1 w.a) l w.ref p :=
    target_parity d _ _ (0 : Site (Torus.cube w.ref)) p
  have q : star (Torus.center (beta 1 w.a) l w.ref p) =
      Torus.center (beta 1 w.a) l w.ref p :=
    target_real _ _ p (0 : Site (Torus.cube w.ref))
  change star _ = _
  rw [Q,star_div₀,star_sub,Y_real,q,star_pow,Complex.star_def,Complex.conj_ofReal,
    mirrorField,Y_mirror,Y_rev,Q,← mul_div_assoc,mul_sub]
  rw [← h]
  rfl

#print axioms pointwise
#print axioms parallel
#print axioms across
#print axioms field_flip

end YMCS.Marked.Corner.Clover
