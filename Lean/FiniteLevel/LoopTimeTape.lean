import LoopTimeCut
/-!
# Finite histories with coincident insertions and absolute Euclidean dates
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

abbrev Tape (D : Type) := List (D × ℕ)

variable {D E F : Type}

def retime (f : D → E) (w : Tape D) : Tape E :=
  w.map fun p => (f p.1,p.2)

@[simp] lemma retime_cons (f : D → E) (x : D × ℕ) (w : Tape D) :
    retime f (x::w) = (f x.1,x.2)::retime f w := rfl

lemma retime_append (f : D → E) (u v : Tape D) :
    retime f (u ++ v) = retime f u ++ retime f v := List.map_append

lemma retime_retime (g : E → F) (f : D → E) (w : Tape D) :
    retime g (retime f w) = retime (fun t => g (f t)) w := by
  simp [retime,Function.comp_def]

lemma retime_id (w : Tape D) : retime (fun t => t) w = w := by
  simp [retime]

lemma retime_congr {f g : D → E} {w : Tape D} (h : ∀ x ∈ w, f x.1 = g x.1) :
    retime f w = retime g w :=
  List.map_congr_left fun x a => congrArg (·,x.2) (h x a)

def move [Add D] (d : D) : Tape D → Tape D := retime (fun t => t+d)
def reverse [Neg D] : Tape D → Tape D := retime (fun t => -t)

lemma move_move [AddSemigroup D] (a b : D) (w : Tape D) :
    move b (move a w) = move (a+b) w := by
  simp only [move,retime_retime,add_assoc]

@[simp] lemma move_zero [AddZeroClass D] (w : Tape D) : move 0 w = w := by
  simp only [move,add_zero,retime_id]

lemma reverse_move [AddCommGroup D] (a : D) (w : Tape D) :
    reverse (move a w) = move (-a) (reverse w) := by
  simp only [move,reverse,retime_retime,neg_add]

@[simp] lemma reverse_reverse [InvolutiveNeg D] (w : Tape D) : reverse (reverse w) = w := by
  simp only [reverse,retime_retime,neg_neg,retime_id]

lemma move_append [Add D] (d : D) (u v : Tape D) :
    move d (u ++ v) = move d u ++ move d v :=
  retime_append _ _ _

variable (C : ℕ → Spatial N)

def films (w : Tape ℤ) : List (Layer N 2) :=
  w.map fun p => insertion (C p.2) p.1

def read (w : Tape ℤ) := Layer.eval (films C w)

@[simp] lemma read_nil (U : Field N) : read C [] U = 1 := rfl

@[simp] lemma read_cons (p : ℤ × ℕ) (w : Tape ℤ) (U : Field N) :
    read C (p::w) U = (insertion (C p.2) p.1).fn U * read C w U := rfl

lemma read_append (u v : Tape ℤ) (U : Field N) :
    read C (u ++ v) U = read C u U * read C v U := by
  simp [read,films,Layer.append]

lemma read_cont (w : Tape ℤ) : Continuous (read C w) :=
  Layer.continuous _

lemma read_le (w : Tape ℤ) (U : Field N) : ‖read C w U‖ ≤ 1 :=
  Layer.norm_le _ _

lemma read_real (w : Tape ℤ) (U : Field N) : conj (read C w U) = read C w U := by
  induction w with
  | nil => simp
  | cons p w ih => simp [ih,insertion_real]

lemma read_gauge (w : Tape ℤ) (g : Frames N) (U : Field N) :
    read C w (rotate g U) = read C w U := by
  induction w with
  | nil => simp
  | cons p w ih => simp [ih,insertion_gauge]

lemma read_move (d : ℤ) (w : Tape ℤ) (U : Field N) :
    read C (move d w) U = read C w (shiftBy d U) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change _ * read C (move d w) U = _
    rw [ih,read_cons,shifted_value,← Int.cast_add]

#print axioms retime_cons
#print axioms retime_append
#print axioms retime_retime
#print axioms retime_id
#print axioms retime_congr
#print axioms move_move
#print axioms move_zero
#print axioms reverse_move
#print axioms reverse_reverse
#print axioms move_append
#print axioms read_nil
#print axioms read_cons
#print axioms read_append
#print axioms read_cont
#print axioms read_le
#print axioms read_real
#print axioms read_gauge
#print axioms read_move

end YMCS.Torus.WilsonLoop.Time
