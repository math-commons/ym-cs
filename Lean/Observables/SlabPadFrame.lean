import SlabPadCenter

/-!
# Turning a rectangular array of clovers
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

def offset (w : Mesh 1) (e i : Axis) := if i = e then unit w else unit w / 2

def anchor (N : Shape) (w : Mesh 1) (e : Axis) : Site N := fun i => (offset w e i : ℕ)

def Frame (w : Mesh 1) (l : ℕ) (N : Shape) (H : ℝ) :=
  ∀ i e, Boxed w.a (beta 1 w.a) l i (anchor N w e) H

def Panel (w : Mesh 1) (l a b c : ℕ) (H : ℝ) :=
  Frame w l (dim (full w c) (full w a) (full w b)) H

lemma board_read (o : Mesh 1) (l : ℕ) (i : Axis) (x : Site o.sides) (T : Finset Vertex) :
    value o.a (beta 1 o.a) l i x 0 T = Board.read l (diag i) o x T := by
  unfold value word Board.read Board.insertions
  simp only [add_zero]

lemma Frame.cycle (o : Mesh 1) (h : Frame o l o.sides H) :
    Frame o l (o.sides ∘ cyc) H := by
  intro i e T
  obtain ⟨R,rfl⟩ := (Finite.injective_iff_surjective.mp
    (show Function.Injective (image Board.turn : Finset Vertex → Finset Vertex) from
      image_injective turn_inj)) T
  have x : anchor (o.sides ∘ cyc) o e = rotateNode (anchor o.sides o (cyc e)) := by
    funext j
    change ((offset o e j : ℕ) : ZMod (o.sides (cyc j)).val) = (offset o (cyc e) (cyc j) : ℕ)
    simp [offset]
  have p : backLabel (diag (cyc i)) = diag i := by fin_cases i <;> rfl
  have y := turn_read l (diag (cyc i)) o (anchor o.sides o (cyc e)) R
  rw [p,← board_read,← board_read] at y
  rw [x,card_image_of_injective _ turn_inj]
  exact (congrArg norm y).le.trans (h _ _ _)

lemma Panel.cycle (A : 0 < a) (B : 0 < b) (D : 0 < c) (h : Panel w l a b c H) :
    Panel w l b c a H := by
  have y : dim (full w a) (full w b) (full w c) =
      (dim (full w c) (full w a) (full w b)) ∘ cyc := by
    funext j;fin_cases j <;> rfl
  unfold Panel
  rw [y]
  exact Frame.cycle (rectangle (arm D) (arm A) (arm B) w) h


lemma offset_eq (w : Mesh 1) (e i : Axis) :
    2*offset w e i = unit w * (if i=e then 2 else 1) := by
  have t : 2*(unit w/2) = unit w := by
    unfold unit Orbit.ticks LengthChange.slots LengthChange.side
    omega
  unfold offset
  split <;> omega

lemma anchor_top (a b : ℕ) (g : 4 ≤ c) (w : Mesh 1) (e : Axis) :
    (anchor (rect a b (cut w c) (cut w c)) w e 2).val = offset w e 2 := by
  apply ZMod.val_natCast_of_lt
  rw [LengthChange.count a b (cut w c) (cut w c)]
  have u := inside w (show 0+4 ≤ c from g)
  rw [Nat.mul_zero] at u
  unfold offset;split <;> omega

lemma anchor_margin (a b : ℕ) (g : 4 ≤ c) (q : 15 ≤ unit w) (e : Axis) :
    margin (cut w c) 2 (anchor (rect a b (cut w c) (cut w c)) w e) := by
  have u := inside w (show 0+4 ≤ c from g)
  rw [Nat.mul_zero] at u
  unfold margin
  rw [anchor_top _ _ g]
  unfold offset; split <;> omega

#print axioms board_read
#print axioms Frame.cycle
#print axioms Panel.cycle
#print axioms offset_eq
#print axioms anchor_top
#print axioms anchor_margin

end YMCS.Marked.Padding
