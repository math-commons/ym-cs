import FlatSeams
/-!
# Coordinates for a finite skew cylinder
A positive time step crossing the cut advances the spatial site
by the inverse permutation. Spatial steps stay in the same layer.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Winding
open MeasureTheory Matrix Torus.Bridge Torus.Vacuum.Forest.Coupling
open scoped ComplexConjugate
variable {S : Type} [Fintype S] [DecidableEq S] {d : Board.Steps S}
  {q n : ℕ} (w : Board.Drift d q) (m : ℤ)

abbrev Points (S : Type) (n : ℕ) := S × Fin (n+1)
abbrev Field (S : Type) (n : ℕ) := Lattice.Links (Points S n)

def grid (n : ℕ) : Lattice.Steps (Points S n) :=
  fun x => Fin.lastCases
    ((Board.boundary w m x.2).symm x.1,finRotate _ x.2)
    (fun i => (d i x.1,x.2))

def signs (x : Points S n) (i : Axis) : ℂ :=
  if i = 2 ∧ x.2 = Fin.last n then -1 else 1

omit [Fintype S] [DecidableEq S] in
lemma space (x : S) (t : Fin (n+1)) (i : Fin 2) :
    grid w m n (x,t) i.castSucc = (d i x,t) := by
  simp [grid]

omit [Fintype S] [DecidableEq S] in
lemma time (x : S) (t : Fin (n+1)) :
    grid w m n (x,t) 2 = ((Board.boundary w m t).symm x,finRotate _ t) := by
  rw [show (2:Axis) = Fin.last 2 from rfl]
  simp only [grid,Fin.lastCases_last]

omit [Fintype S] [DecidableEq S] in
lemma flat (n : ℕ) : Lattice.Sheet (grid w m n) signs := by
  constructor
  · intro x i
    unfold signs
    split <;> simp
  rintro ⟨x,t⟩ i j h
  by_cases v : j = 2
  · subst j
    cases i using Fin.lastCases
    · exact (h rfl).elim
    rw [space]
    rfl
  simp [signs,v]

def ribbon (U : Field S n) : Board.Ribbon S n :=
  (fun t a => U ((a.1,t),a.2.castSucc),fun t x => U ((x,t),2))

def assemble (a : Board.Ribbon S n) : Field S n :=
  fun e => Fin.lastCases (a.2 e.1.2 e.1.1) (fun i => a.1 e.1.2 (e.1.1,i)) e.2

omit [Fintype S] [DecidableEq S] in
lemma restore (a : Board.Ribbon S n) : ribbon (assemble a) = a := by
  refine Prod.ext (funext fun t => funext fun x => ?_) (funext fun t => funext fun x => ?_)
  · simp [ribbon,assemble]
  change assemble a ((x,t),Fin.last 2) = _
  simp only [assemble,Fin.lastCases_last]

omit [DecidableEq S] in
lemma law (S : Type) [Fintype S] (n : ℕ) :
    MeasurePreserving (ribbon (S:=S) (n:=n)) (Lattice.law (Points S n))
      (Strip.periodic (Board.sides S) (Board.upright S) n) := by
  have c : Continuous (ribbon (S:=S) (n:=n)) := by unfold ribbon; fun_prop
  haveI : (Board.sides S).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (Board.upright S).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (Measure.pi (fun _ : Fin (n+1) => Board.sides S)).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  haveI : (Measure.pi (fun _ : Fin (n+1) => Board.upright S)).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  haveI : (Strip.periodic (Board.sides S) (Board.upright S) n).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  exact preserve c rfl (fun _ _ => rfl) (fun a => ⟨_,restore a⟩)

end Winding

#print axioms Winding.space
#print axioms Winding.time
#print axioms Winding.flat
#print axioms Winding.restore
#print axioms Winding.law

end FiveBox
end YMCS.Marked.FiniteLevel
