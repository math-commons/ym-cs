import GaugeGrid
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

variable (P : Grid M h)

def nextBox (M : Shape) (h : ℕ) (o : Box) (c : Code) : Box :=
  fun i => if c i then advance h (M i).val (o i) else o i
def gap (M : Shape) (h : ℕ) (o : Box) (c : Code) : Box :=
  fun i => if c i then width h (M i).val (o i) else 0
def place (M : Shape) (o : Box) : Site M := fun i => ↑(o i)

lemma Grid.meet (j : ℕ) (a : j < k) (b : k < 4) (x : Site M) :
    ∃ c, P.origin j x = nextBox M h (P.origin k x) c ∧
      gap M h (P.origin k x) c + P.delta j x = P.delta k x := by
  have g (i : Axis) : ∃ u : Bool,
      (P.cell j x i).z = (if u then advance h (M i).val (P.cell k x i).z else (P.cell k x i).z) ∧
      (if u then width h (M i).val (P.cell k x i).z else 0) + (P.cell j x i).e =
        (P.cell k x i).e := by
    rcases (P.cell k x i).compare (P.cell j x i) P.pos
        (Nat.mul_le_mul_left _ a.le) (top_shift b) with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨false,l,by simpa using r⟩
    · exact ⟨true,l,r⟩
  choose c u v using g
  exact ⟨c,funext u,funext v⟩

lemma Grid.reach (k : ℕ) (x : Site M) :
    place M (P.origin k x) + place M (P.delta k x) = x :=
  funext fun i => (P.cell k x i).ends

lemma Grid.travel (k : ℕ) (x : Site M) (c : Code) :
    place M (P.origin k x) + place M (gap M h (P.origin k x) c) =
      place M (nextBox M h (P.origin k x) c) := by
  funext i
  simp only [place,Pi.add_apply,origin,gap,nextBox]
  cases c i
  · simp
  · exact (P.cell k x i).base.cast_next.symm

end
end YMCS.Torus.GaugeCover
