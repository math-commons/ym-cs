import LoopTimeAuxShear
/-!
# Free one-dimensional antiperiodic auxiliary cycle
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

abbrev Clock (n : ℕ) := Unit × Fin (n+1)
def seam (n : ℕ) := TimeCycle.shift Unit ℂ n
def delay (n : ℕ) : Mat (Clock n) := 1 - seam n

lemma delay_det (n : ℕ) : (delay n).det = 2 := by
  have h := antiperiodic (n:=n) (fun _ => (1 : Mat Unit))
  have e (t : Fin (n+1)) : partialProduct (fun _ => (1 : Mat Unit)) t = 1 := by
    induction t using Fin.induction with
    | zero => simp [partialProduct]
    | succ t ih => rw [first,ih,Matrix.one_mul]
  rw [e,GaugeTime.diagonal_id,Matrix.one_mul] at h
  rw [delay,seam,h,← two_smul ℂ (1 : Mat Unit),det_smul,det_one]
  simp

def inverseClock (n : ℕ) : Mat (Clock n) :=
  Matrix.of fun i j => if j.2 ≤ i.2 then (1:ℂ)/2 else -(1:ℂ)/2

lemma seam_column (A : Mat (Clock n)) (i j : Clock n) :
    (A * seam n) i j =
      A i (Seam.move Unit n j) * (if j.2 = Fin.last n then -1 else 1) := by
  simp [seam,Matrix.mul_apply,Seam.seam_entry,mul_ite]

end Aux
end Charge

#print axioms Charge.Aux.delay_det
#print axioms Charge.Aux.seam_column

end YMCS.Torus.WilsonLoop.Time
