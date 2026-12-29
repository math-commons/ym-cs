import SlabPadIteration

/-!
# Translated vertices and their continuum coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}
open Five.Exterior
open ThermalBound (Scalar)
variable {V : Fin n → Vertex}

def code (e : Axis) (v : Vertex) (i : Axis) : ℕ :=
  if v i then 0 else if i=e then 2 else 1

def point (N : Shape) (w : Mesh 1) (e : Axis) (v : Vertex) : Site N :=
  Board.site (anchor N w e) v + (fun i => anchor N w e i + 1)

lemma code_le (e : Axis) (v : Vertex) (i : Axis) : code e v i ≤ 2 := by
  unfold code;split_ifs <;> decide

lemma point_eq (N : Shape) (w : Mesh 1) (e : Axis) (v : Vertex) (i : Axis) :
    point N w e v i =
      ((unit w * code e v i + (if v i then 0 else 1) : ℕ) : ZMod (N i).val) := by
  simp only [point,Pi.add_apply,Board.site,anchor,code]
  cases v i
  · simp only [Bool.false_eq_true,↓reduceIte,← offset_eq]
    push_cast
    ring
  simp

def array (A : 0 < a) (B : 0 < b) (D : 0 < c) (e : Axis)
    (V : Fin n → Vertex) (w : Mesh 1) : Observation 1 n :=
  ⟨rectangle (arm D) (arm A) (arm B) w,fun j => point _ w e (V j),fun _ _ => 0⟩

def pattern (a b c : ℕ) (e : Axis) (V : Fin n → Vertex) : Samples n :=
  (![length a,length b,length c],fun j i => (code e (V j) i:ℝ) / (2*whole a b c i))

lemma at_point (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c)
    (e : Axis) (V : Fin n → Vertex) (j : Fin n) (i : Axis) (w : Mesh 1) :
    let o := array (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e V w
    (o.node j i).val = unit w*code e (V j) i + (if V j i then 0 else 1) := by
  intro o
  change (point o.grid.sides w e (V j) i).val = _
  rw [point_eq]
  apply ZMod.val_natCast_of_lt
  rw [show (o.grid.sides i).val = 2*(unit w*whole a b c i) from
    side_value (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e i w]
  have r := Nat.mul_le_mul_left (unit w) (axes A B D i)
  have t := Nat.mul_le_mul_left (unit w) (code_le e (V j) i)
  have := unit_big w
  split <;> omega

#print axioms code_le
#print axioms point_eq
#print axioms at_point

end YMCS.Marked.Padding
