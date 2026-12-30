import WOffsetMirror
/-! Cyclic rotations into either spatial direction preserve the full signed expectation. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Tile
open Rigid (axisMap turn look mapped advance)
open Charge (cycle)
variable {p : Rigid.Order}

def Proper (p : Rigid.Order) := p = cycle ∨ p = cycle * cycle

lemma around (p : Rigid.Order) (U : Field N) : axisMap (p * p) U =
    axisMap p (axisMap p U) := by
  funext e
  obtain ⟨x,i⟩ := e
  have eq : turn (p * p) N x = turn p N (turn p (N ∘ p) x) := by
    funext j
    obtain ⟨t,rfl⟩ := (p * p).surjective j
    exact (look (N:=N) (p*p) x t).trans ((look p (turn p (N ∘ p) x) (p t)).trans
      (look (N:=N ∘ p) p x t)).symm
  exact congrArg (fun z => U (z,p (p i))) eq

lemma Proper.law (a : Proper p) {F : Field (N ∘ p) → ℂ} (c : Continuous F) :
    expectation β k F = expectation β k (fun U => F (axisMap p U)) := by
  rcases a with rfl|rfl
  · exact Charge.cyclic_mean β k c
  refine (Charge.cyclic_mean (N:=N ∘ cycle) β k c).trans ?_
  have d : Continuous (axisMap (N:=N ∘ cycle) cycle) :=
    continuous_pi fun _ => continuous_apply _
  refine (Charge.cyclic_mean (N:=N) β k (c.comp d)).trans ?_
  exact congrArg (expectation β k) (funext fun U => congrArg F (around cycle U).symm)

lemma rotate_run (p : Rigid.Order) (U : Field N) (i : Axis) (x : Site (N ∘ p)) (a : ℕ) :
    run i (axisMap p U) x a = run (p i) U (turn p N x) a := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => rw [Tile.succ,Tile.succ,mapped,ih,advance]

lemma rotate_reach (p : Rigid.Order) (N : Shape) (i : Axis) (x : Site (N ∘ p)) (a : ℕ) :
    turn p N (reach i x a) = reach (p i) (turn p N x) a := by
  induction a generalizing x with
  | zero => rw [reach_zero,reach_zero]
  | succ a ih => rw [Tile.plus,Tile.plus,ih,advance]

structure StripFrame where
  axes : Rigid.Order
  cross : Axis
  transverse : cross ≠ 2
  rotates : Proper axes
  plane : (axes 2 = 0 ∧ axes cross = 1) ∨ (axes 2 = 1 ∧ axes cross = 0)

namespace StripFrame

def first : StripFrame :=
  ⟨cycle * cycle,0,by decide,Or.inr rfl,by decide⟩

def second : StripFrame :=
  ⟨cycle,1,by decide,Or.inl rfl,by decide⟩

variable (P : StripFrame)

abbrev grid (N : Shape) := N ∘ P.axes

lemma even (h : EvenBox N) : EvenBox (P.grid N) := fun i => h (P.axes i)

lemma orient (U : Field N) (x : Site (P.grid N)) (a : ℕ) :
    (rectangle x 2 P.cross a a).value (axisMap P.axes U) =
    (rectangle (turn P.axes N x) 0 1 a a).value U := by
  have E : (rectangle x 2 P.cross a a).hol (axisMap P.axes U) =
      (rectangle (turn P.axes N x) (P.axes 2) (P.axes P.cross) a a).hol U := by
    simp only [Tile.rect,rotate_run,rotate_reach]
  rw [Contour.value,E]
  rcases P.plane with ⟨z,w⟩|⟨z,w⟩
  · rw [z,w];rfl
  · rw [z,w];exact Tile.flip _ _ _ _ _ _

end StripFrame
#print axioms Proper.law
#print axioms StripFrame.orient

end YMCS.Torus.WilsonLoop.Time.Separation
