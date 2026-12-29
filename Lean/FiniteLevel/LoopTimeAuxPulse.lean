import LoopTimeAuxInsert
/-!
# One-time sources with arbitrary spatial rows and columns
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

def pulseAt {α : Type} [Zero α] (s : T n) (x : α) : T n → α :=
  fun t => if t=s then x else 0

omit [DecidableEq I] in
lemma pulse_column (P : T n → Mat I) (v : Matrix I Unit ℂ) (s : T n)
    (i : I × T n) (z : Clock n) :
    V P (pulseAt s v) i z = if z = ((),s) then
      (if i.2=s then (P s*v) i.1 () else 0) else 0 := by
  obtain ⟨a,t⟩ := i
  obtain ⟨⟨⟩,r⟩ := z
  by_cases e : t = r
  · subst t
    by_cases h : r = s <;> simp [V,pulseAt,blockDiagonal_apply,h]
  by_cases h : r = s
  · subst r
    simp [V,pulseAt,blockDiagonal_apply,e]
  simp [V,pulseAt,blockDiagonal_apply,h,e]

omit [Fintype I] [DecidableEq I] in
lemma pulse_row (u : Matrix Unit I ℂ) (t : T n)
    (j : I × T n) (z : Clock n) :
    blockDiagonal (pulseAt t u) z j = if z = ((),t) then
      (if j.2=t then u () j.1 else 0) else 0 := by
  obtain ⟨a,s⟩ := j
  obtain ⟨⟨⟩,r⟩ := z
  by_cases h : r = t
  · subst r
    simp [pulseAt,blockDiagonal_apply,eq_comm]
  by_cases e : r = s
  · subst s
    simp [pulseAt,blockDiagonal_apply,h]
  simp [blockDiagonal_apply,h,e]

end Aux
end Charge

#print axioms Charge.Aux.pulse_column
#print axioms Charge.Aux.pulse_row

end YMCS.Torus.WilsonLoop.Time
