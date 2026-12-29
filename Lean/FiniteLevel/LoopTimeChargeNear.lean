import LoopTimeChargeVertical
/-!
# The forward column lies in the near half-space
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

lemma adjacent_height (t : Fin (n+1)) :
    (central x q).height (point e (δ 1 x,t)) = 1 := by
  change (x.2 + 1 - x.2).val = 1
  rw [add_sub_cancel_left,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt]
  unfold endIndex at q
  omega

lemma past_height (t : Fin (n+1)) :
    (central x q).height (point e (previous x 1,t)) = endIndex r := by
  change (x.2 - 1 - x.2).val = endIndex r
  rw [show x.2-1-x.2 = -1 by abel]
  generalize (N 1).val = l at q ⊢
  rw [q,ZMod.val_neg_one]

lemma near (d : NoSelf N) (p : 0 ≤ β) (t : ℝ) (a : Line N) :
    NearSide (central x q) (vertical e x d p t a x rfl).fn := by
  intro B U V
  let c := central x q
  have z : Tracks e (c.paste B U V) (c.paste B U U) x := by
    intro s
    exact (wall_tracks e x q B U V (y:=x) rfl s).trans
      (wall_tracks e x q B U U (y:=x) rfl s).symm
  have f : Tracks e (c.paste B U V) (c.paste B U U) (δ 1 x) := by
    intro s
    refine c.paste_near B U V U (point e (δ 1 x,s),2) ?_
    change c.height _ + 0 ≤ c.width
    rw [adjacent_height]
    exact le_trans (by decide : 1 + 0 ≤ 2) c.two
  have k : Crosses e (c.paste B U V) (c.paste B U U) (x,1) := by
    intro s
    refine c.paste_near B U V U (point e (x,s),1) ?_
    change c.height _ + 1 ≤ c.width
    rw [central_height e x q (y:=x) rfl]
    exact le_trans (by decide : 0 + 1 ≤ 2) c.two
  exact spoke_eq e β t a z z f k

end Charge

#print axioms Charge.adjacent_height
#print axioms Charge.past_height
#print axioms Charge.near

end YMCS.Torus.WilsonLoop.Time
