import WilsonSmallSide
import LoopTimeConvex
/-!
# A square at time u is exactly the required spatial insertion
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum Bridge
open YMCS.Marked YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}


lemma translated (x v : Site N) (U : Field N) (L : List Dir) :
    (links (Rigid.slide v U)).along x L = (links U).along (x+v) L := by
  induction L generalizing x with
  | nil => simp [Links.along]
  | cons j L ih =>
    rw [Links.along,Links.along,ih]
    congr 1
    · simp only [links,Rigid.slide,Rigid.addr,Equiv.coe_addRight]
      rw [sub_add_eq_add_sub]
    congr 1
    exact add_right_comm _ _ _

def boxSquare (N : Shape) (a : ℕ) : Spatial N where
  toContour := squareLoop 0 0 1 a
  at_zero := rfl
  flat := by
    intro x hx
    simp only [squareLoop,rectangle,forward,List.mem_append,List.mem_replicate] at hx
    rcases hx with (((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩) <;> decide

lemma date (u : ℕ) : Plane.join (0:Plane.Base N) (u:Time.Stamp N) =
    lagSite (0:Site N) 2 false u := by
  funext i
  fin_cases i <;> simp [Plane.join,lagSite,tick,nsmul_eq_mul]

theorem at_date (u : ℕ) (U : Field N) :
    (Time.insertion (boxSquare N a) u).fn U =
    (squareLoop (lagSite 0 2 false u) 0 1 a).value U := by
  rw [← zero_add (u:Time.Stamp N),← Time.shifted_value,Time.insertion_zero]
  unfold Contour.value Contour.hol Time.shiftBy
  rw [translated,date]
  change ((links U).along (0 + lagSite 0 2 false u) _).val.trace / 2 = _
  rw [zero_add]
  rfl

#print axioms translated
#print axioms boxSquare
#print axioms date
#print axioms at_date
end YMCS.Torus.WilsonLoop.Profile
