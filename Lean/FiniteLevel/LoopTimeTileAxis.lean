import LoopTimeTileShift
/-!
# Straight winding tapes in the common time insertion convention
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
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable (a : Fin 2) (t : Stamp N)

lemma position (s : ℕ) :
    Plane.join 0 (t+(s:Stamp N)) = reach 2 (Plane.join 0 t) s := by
  funext i
  fin_cases i <;> simp [reach,Plane.join,nsmul_eq_mul]

lemma placed (U : Field N) :
    (insertion (Spatial.winding N a) t).fn U = (wind (Plane.join 0 t) a.castSucc).value U := by
  rw [← zero_add t,← shifted_value,insertion_zero,zero_add]
  change (wind 0 a.castSucc).value (shiftBy t U) = _
  rw [Contour.value,Contour.value,wind_hol,wind_hol,shiftBy,run_slide]
  rw [show Rigid.addr (Plane.join 0 t) 0 = Plane.join 0 t from zero_add _]

def moved (s : ℕ) (U : Field N) :=
  (insertion (Spatial.winding N a) t).fn U - (insertion (Spatial.winding N a) (t+(s:Stamp N))).fn U

lemma moved_eq (s : ℕ) :
    moved a t s = jump a.castSucc 2 (Plane.join 0 t) s := by
  funext U
  rw [moved,placed,placed,position,jump]

def watches (w : Tape ℤ) :=
  read (fun _ => Spatial.winding N a) w

lemma watches_on (e : a.castSucc ≠ k) (v : 2 ≠ k) (w : Tape ℤ) :
    On k (Plane.join 0 t) (watches (N:=N) a w) := by
  intro U V h
  induction w with
  | nil => rfl
  | cons q w ih =>
    have m : Plane.join (N:=N) 0 (q.1:Stamp N) k = Plane.join 0 t k := by
      fin_cases k <;> simp_all [Plane.join]
    unfold watches at *
    rw [read_cons,read_cons,placed,placed,ih,
      wind_on e (Plane.join 0 _) U V (fun y r z => h y r (z.trans m))]

end Tile

#print axioms Tile.position
#print axioms Tile.placed
#print axioms Tile.moved_eq
#print axioms Tile.watches_on

end YMCS.Torus.WilsonLoop.Time
