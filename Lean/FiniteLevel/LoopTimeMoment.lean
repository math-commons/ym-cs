import LoopTimeTape
import ScreenBound
/-!
# Volume-independent thermal bounds and the stationary reflection kernel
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

variable (β : ℝ) (l : ℕ) (C : ℕ → Spatial N)

/-- Each entry is an integer time and a loop label. -/
def moment (w : Tape ℤ) := expectation β l (read C w)

def pair (x y : Tape ℤ) := moment β l C (reverse x ++ y)

lemma moment_le (a : EvenBox N) (w : Tape ℤ) : ‖moment β l C w‖ ≤ 1 :=
  Layer.expectation_bound a β l _

lemma pair_le (a : EvenBox N) (x y : Tape ℤ) : ‖pair β l C x y‖ ≤ 1 :=
  moment_le _ _ _ a _

lemma moment_one (a : EvenBox N) (b : 1 ≤ β) : moment β l C [] = 1 := by
  obtain ⟨_,e⟩ := even_time a
  have z : Z N β l ≠ 0 := by
    rw [total_real e,Ne,Complex.ofReal_eq_zero]
    exact (total_pos e l β a b).ne'
  simp only [moment,expectation,read_nil,mul_one]
  exact div_self z

lemma moment_move (d : ℤ) (w : Tape ℤ) : moment β l C (move d w) = moment β l C w := by
  have e : read C (move d w) = fun U => read C w (shiftBy d U) := funext (read_move C d w)
  rw [moment,e,stationary _ _ _ (read_cont C w),moment]

lemma moment_comm (x y : Tape ℤ) : moment β l C (x ++ y) = moment β l C (y ++ x) := by
  unfold moment
  exact congrArg _ (funext fun U => by rw [read_append,read_append,mul_comm])

lemma pair_move (a b : ℤ) (x y : Tape ℤ) :
    pair β l C (move a x) (move b y) = pair β l C x (move (a+b) y) := by
  rw [pair,← moment_move β l C a,reverse_move,move_append,move_move,move_move,
    neg_add_cancel,move_zero,add_comm b,pair]

def Front (N : Shape) (w : Tape ℤ) : Prop :=
  ∀ x ∈ w, 0 ≤ x.1 ∧ x.1+x.1 < ((N 2).val:ℤ)

lemma front_early {x : ℤ} (a : 0 ≤ x) (b : x+x < ((N 2).val:ℤ)) :
    Early (N:=N) x := by
  have h := ZMod.val_intCast (n:=(N 2).val) x
  rw [Int.emod_eq_of_lt a (by omega)] at h
  unfold Early
  omega

variable {n : ℕ} (e : (N 2).val = endIndex n+1)
lemma read_near {w : Tape ℤ} (a : Front N w) : NearSide (origin e) (read C w) := by
  intro B U V
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨h,g⟩ := a x List.mem_cons_self
    rw [read_cons,read_cons,insertion_near e _ _ (front_early h g) B U V,
      ih (fun p t => a p (List.mem_cons_of_mem _ t))]

lemma read_reverse (w : Tape ℤ) (U : Field N) :
    read C w ((origin e).mirror U) = read C (reverse w) U := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change _ = (insertion (C x.2) ((-x.1:ℤ):Stamp N)).fn U * read C (reverse w) U
    rw [read_cons,mirrored_value,ih,Int.cast_neg]

lemma pair_eq (x y : Tape ℤ) :
    pair β l C x y = expectation β l (fun U => read C (reverse x) U * read C y U) :=
  congrArg _ (funext (read_append C _ _))

#print axioms moment_le
#print axioms pair_le
#print axioms moment_one
#print axioms moment_move
#print axioms moment_comm
#print axioms pair_move
#print axioms front_early
#print axioms read_near
#print axioms read_reverse
#print axioms pair_eq

end YMCS.Torus.WilsonLoop.Time
