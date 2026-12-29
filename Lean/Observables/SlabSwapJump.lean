import SlabSwapSites

/-!
# The reflected second difference on one lattice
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

variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

theorem jump_cost (e : t = s+1+(r+1+n)) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (w : Mesh 1) (l i : ℕ) (P : Plan m) :
    jump w l P (fun j => B j + Sewing.atTime _ (s+1)) (fun j => B j + Sewing.atTime _ (n+1)) ≤
      4 * Padding.factor (beta 1 w.a) l a b r s i * Padding.factor (beta 1 w.a) l a b n i t *
        |LengthChange.price (beta 1 w.a) l a b s n| * |pairing w l P A A| := by
  let f := inset w l P A
  let G := fun U => entry w l P (fun j => B j + Sewing.atTime _ (s+1)) U -
      entry w l P (fun j => B j + Sewing.atTime _ (n+1)) U
  have y (U : Field (rect a b t t)) :
      swapRead (N:=rect a b t t) e f (early (LengthChange.count a b t t) U) = G U :=
    congrArg₂ (· - ·) (placed_inset e h g w l P U)
      (placed_inset (n:=s) (s:=n) (by omega) h g w l P U)
  have q := square_identify (beta 1 w.a) l (LengthChange.count a b t t) _ G y
  have u := square_identify (beta 1 w.a) l (LengthChange.count a b r r) f (entry w l P A)
    (entry_early _ g w l P)
  have v := square_swap (held w) l a b i e f ((entry_cont w l P A).comp fill_cont)
  refine (jump_eq w l P _ _).ge.trans (q.ge.trans (v.trans_eq ?_))
  rw [u];rfl

def shifted (P : Plan m) (c : ℕ) : Coordinates m :=
  fun w j i => round P w j i + if i=2 then (↑(cut w c + 1) : ℤ) else 0

lemma shifted_lattice (N : Shape) (P : Plan m) (c : ℕ) (w : Mesh 1) :
    lattice N (shifted P c) w =
      fun j => lattice N (round P) w j + Sewing.atTime _ (cut w c + 1) := by
  funext j i
  by_cases h : i = 2
  · subst i; simp [lattice,shifted,Sewing.atTime]
  simp [lattice,shifted,Sewing.atTime,h]

lemma shifted_tracks (P : Plan m) (q : 0 < c) :
    Tracks (move P ((c:ℝ)/3)) (shifted P c) := by
  intro j i
  by_cases h : i = 2
  · subst i
    have v := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (c:ℝ)
    have y := (round_tracks P j 2).add v
    rw [show (1:ℝ)/3*c = c/3 by ring] at y
    refine y.congr fun w => ?_
    simp only [shifted,if_true,BoxControl.cut_eq w q,BoxControl.unit]
    push_cast
    ring
  simpa [move,shift,clock,h,shifted] using round_tracks P j i

#print axioms jump_cost
#print axioms shifted_lattice
#print axioms shifted_tracks

end YMCS.Marked.InfiniteBox
