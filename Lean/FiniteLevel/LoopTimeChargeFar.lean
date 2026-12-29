import LoopTimeChargeNear
/-!
# The backward column lies in the far half-space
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable (x : Base N)

variable {r : ℕ} (q : (N 1).val = endIndex r + 1)

lemma past_eq (s : Fin (n+1)) (B U V : Field N) (j : Axis) :
    let c := central x q
    let i := (point e (previous x 1,s),j)
    c.paste B U V i = c.paste B V V i := by
  have h : ¬ (central x q).inside ((central x q).long j) (point e (previous x 1,s)) := by
    unfold Cut.inside
    rw [past_height]
    change ¬ endIndex r + _ ≤ r+2
    unfold endIndex
    omega
  simp only [Cut.paste,if_neg h]

lemma far (d : NoSelf N) (p : 0 ≤ β) (t : ℝ) (a : Line N) :
    FarSide (central x q) (vertical e x d p t a (previous x 1) rfl).fn := by
  intro B U V
  let c := central x q
  have z : Tracks e (c.paste B U V) (c.paste B V V) x := by
    intro s
    exact (wall_tracks e x q B U V (y:=x) rfl s).trans
      (wall_tracks e x q B V V (y:=x) rfl s).symm
  have f : Tracks e (c.paste B U V) (c.paste B V V) (previous x 1) :=
    fun s => past_eq e x q s B U V 2
  have k : Crosses e (c.paste B U V) (c.paste B V V) (previous x 1,1) :=
    fun s => past_eq e x q s B U V 1
  have w : Tracks e (c.paste B U V) (c.paste B V V) (dst (previous x 1,1)) := by
    change Tracks _ _ _ (δ 1 (previous x 1))
    rw [previous_next]
    exact z
  exact spoke_eq e β t a z f w k

end Charge

#print axioms Charge.past_eq
#print axioms Charge.far

end YMCS.Torus.WilsonLoop.Time
