import SlabSwapCost

/-!
# Translating a marked word inside a longer lattice slab
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Sewing (move_point)

lemma segment_shift (e : t = s+1+(r+1+n)) (q : Cut N t) (U : Field N) :
    Padding.segment e (early q U) =
      Strip.left (m:=r) (n:=s+1+n) (by omega) (early q (slide (Sewing.atTime N (s+1)) U)) := by
  apply Prod.ext
  · funext j x
    exact congrArg (fun z => U (z,x.2.castSucc))
      (move_point q x.1 (s+1) ⟨j.val,by omega⟩ ⟨s+1+j.val,by omega⟩ rfl)
  funext j x
  exact congrArg (fun z => U (z,2))
    (move_point q x (s+1) ⟨j.val,by omega⟩ ⟨s+1+j.val,by omega⟩ rfl)

variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

def inset (w : Mesh 1) (l : ℕ) (P : Plan m)
    (A : Fin m → Site (rect a b r r)) (U : Port a b r) :=
  entry w l P A (LinkRP.fill U)

lemma placed_inset (e : t = s+1+(r+1+n)) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (w : Mesh 1) (l : ℕ) (P : Plan m)
    (U : Field (rect a b t t)) :
    inset w l P A (Padding.segment (N:=rect a b t t) e (early (N:=rect a b t t) (LengthChange.count a b t t) U)) =
      entry w l P (fun j => B j + Sewing.atTime _ (s+1)) U := by
  rw [segment_shift]
  unfold inset entry
  refine prod_congr rfl fun j _ => ?_
  have v := matched (s:=s+1+n) (by omega) (h j) (g j) (slide (Sewing.atTime _ (s+1)) U)
    (beta 1 w.a) (P.labels j)
  rw [Y_slide] at v
  exact congrArg (fun y => (y - center (beta 1 w.a) l w.ref (P.labels j))/(w.a:ℂ)^3) v

def pairing (w : Mesh 1) (l : ℕ) (P : Plan m) (A B : Fin m → Site N) :=
  (innerRP (beta 1 w.a) l (entry w l P A) (entry w l P B)).re

def jump (w : Mesh 1) (l : ℕ) (P : Plan m) (A B : Fin m → Site N) :=
  pairing w l P A A - pairing w l P B A - (pairing w l P A B - pairing w l P B B)

lemma jump_eq (w : Mesh 1) (l : ℕ) (P : Plan m) (A B : Fin m → Site N) :
    let F := fun U => entry w l P A U - entry w l P B U
    (innerRP (beta 1 w.a) l F F).re = jump w l P A B := by
  dsimp only
  have u := entry_cont w l P A
  have v := entry_cont w l P B
  have g : Continuous (fun U => entry w l P A U - entry w l P B U) := u.sub v
  rw [inner_sub_right _ _ u v g,inner_sub_left _ _ u v u,inner_sub_left _ _ u v v]
  simp only [jump,pairing,Complex.sub_re]

#print axioms segment_shift
#print axioms placed_inset
#print axioms jump_eq

end YMCS.Marked.InfiniteBox
