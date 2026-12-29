import WilsonTranslation
/-!
# The raw ridge and disconnected part as stationary time moments
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Time
open scoped ComplexOrder
variable (C : Spatial N) (e : EvenBox N) (f : 1 ≤ β)


def once : Tape ℤ := [(0,0)]
def mark (C : Spatial N) := fun (_ : ℕ) => C

def ridge (β : ℝ) (k : ℕ) (C : Spatial N) (u : ℤ) :=
  pair β k (mark C) once (move u once)

lemma word_date (u : ℤ) (U : Field N) :
    read (mark C) (move u once) U = (insertion C u).fn U := by
  simp [move,retime,once,mark]

lemma word_zero (U : Field N) :
    read (mark C) once U = C.value U := by
  simpa [insertion_zero] using word_date C 0 U

lemma once_mean :
    Time.moment β k (mark C) once = shapeMean β k C.toContour :=
  congrArg _ (funext (word_zero C))

lemma once_reverse : reverse once = once := by simp [reverse,once,retime]

theorem ridge_eq (u : ℤ) :
    ridge β k C u = expectation β k (fun U => C.value U * (insertion C u).fn U) := by
  rw [ridge,pair_eq,once_reverse]
  simp_rw [word_zero,word_date]

def normalized (β : ℝ) (k : ℕ) (C : Spatial N) (u : ℤ) :=
  ridge β k C u / shapeMean β k C.toContour ^ 2

lemma insertion_mean (u : Stamp N) :
    expectation β k (insertion C u).fn = shapeMean β k C.toContour := by
  have h : (insertion C u).fn = fun U => C.value (shiftBy u U) := by
    funext U
    rw [← insertion_zero,shifted_value,zero_add]
  rw [h,stationary _ _ _ C.continuous]
  rfl

theorem normalized_eq (u : ℕ) :
    normalized β k (boxSquare N a) u = relative β k (squareLoop (0:Site N) 0 1 a)
      (squareLoop (lagSite 0 2 false u) 0 1 a) := by
  have h := insertion_mean (β:=β) (k:=k) (boxSquare N a) u
  rw [funext (at_date u)] at h
  rw [normalized,ridge_eq,Int.cast_natCast,Marked.Ball.Selection.relative,sq]
  simp_rw [at_date]
  unfold shapeMean at h ⊢
  rw [h]
  rfl

#print axioms ridge
#print axioms word_date
#print axioms word_zero
#print axioms once_mean
#print axioms ridge_eq
#print axioms insertion_mean
#print axioms normalized_eq
end YMCS.Torus.WilsonLoop.Profile
