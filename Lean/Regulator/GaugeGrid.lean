import GaugeTaper
import GaugeBlend
import ForwardThreshold
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

abbrev Box := Axis → ℕ

structure Grid (M : Shape) (h : ℕ) : Prop where
  pos : 0 < h
  tall : Tall (8*h) M

variable (P : Grid M h)

def Grid.cell (P : Grid M h) (k : ℕ) (x : Site M) (i : Axis) :=
  loc P.pos (P.tall i) (stagger h k) (x i)

def Grid.origin (P : Grid M h) (k : ℕ) (x : Site M) : Box :=
  fun i => (P.cell k x i).z

def Grid.delta (P : Grid M h) (k : ℕ) (x : Site M) : Box :=
  fun i => (P.cell k x i).e

lemma Grid.range (a : k < 4) (x : Site M) (i : Axis) :
    P.delta k x i < 22*h := by
  have u := (P.cell k x i).hi
  have v := (P.cell k x i).base.bounds P.pos
  have e := top_shift (h := h) a
  unfold delta
  omega

def Grid.height (P : Grid M h) (k : ℕ) (x : Site M) :=
  univ.inf' univ_nonempty (fun i => (P.cell k x i).taper)

lemma Grid.attained (k : ℕ) (x : Site M) :
    ∃ i, P.height k x = (P.cell k x i).taper := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_inf' univ_nonempty (fun i => (P.cell k x i).taper)
  exact ⟨i,e⟩

lemma Grid.below (k : ℕ) (x : Site M) (i : Axis) :
    P.height k x ≤ (P.cell k x i).taper :=
  inf'_le _ (mem_univ i)

lemma Grid.cap (k : ℕ) (x : Site M) : P.height k x ≤ h :=
  (P.below k x 0).trans (Loc.cap _)

/-- Each axis can spoil at most one colour. -/
lemma Grid.plateau (x : Site M) : ∃ t : Fin 4, P.height t x = h := by
  by_contra! bad
  choose i a using fun t : Fin 4 => P.attained t x
  have d (u v : Fin 4) (j : u < v) : i u ≠ i v := by
    intro w
    rcases (P.cell v x (i v)).cover (P.cell u x (i v)) P.pos (spacing j)
      (top_shift v.isLt) with e|e
    · exact bad v ((a v).trans e)
    · exact bad u ((a u).trans (by rw [w]; exact e))
  have q : Function.Injective i := fun u v w => by
    rcases lt_trichotomy u v with y|y|y
    · exact (d u v y w).elim
    · exact y
    · exact (d v u y w.symm).elim
  simpa [Axis] using Fintype.card_le_of_injective i q

end
end YMCS.Torus.GaugeCover
