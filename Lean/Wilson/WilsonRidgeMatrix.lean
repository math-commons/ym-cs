import WilsonVacuum
/-!
# The centered, expectation-normalized square matrix on any finite time section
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

open YMCS.Marked
variable {A : Type} [Fintype A]


def columns (x : A → ℤ) : Option A → Tape ℤ
  | none => []
  | some i => move (x i) once

def weights (z : ℂ) : Option A → ℂ
  | none => 1
  | some _ => z⁻¹

include e f in
theorem vacuum_profile (x : A → ℤ) (u : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val)
    (nz : shapeMean β k C.toContour ≠ 0) :
    LinkRP.formPositive (vacuum (fun i j => normalized β k C (x i+x j))) := by
  have fr : ∀ j, Front N (columns x j)
    | none => fun _ h => (List.not_mem_nil h).elim
    | some j => once_front (u j).1 (u j).2
  have h := rescale (site_form k (mark C) e f (columns x) fr)
    (weights (shapeMean β k C.toContour))
  apply Eq.mp (congrArg LinkRP.formPositive ?_) h
  funext i j
  cases i with
  | none =>
    cases j with
    | none =>
      change 1 * conj (1:ℂ) * Time.moment β k (mark C) [] = 1
      rw [Time.moment_one _ _ _ e f,map_one,one_mul,mul_one]
    | some j =>
      rw [weights,weights,columns,columns,mean_right,map_inv₀,mean_real C e f,
        one_mul,inv_mul_cancel₀ nz,vacuum]
      simp
  | some i =>
    cases j with
    | none =>
      rw [weights,weights,columns,columns,mean_left,map_one,mul_one,inv_mul_cancel₀ nz,vacuum]
      simp
    | some j =>
      rw [weights,weights,columns,columns,pair_move,map_inv₀,mean_real C e f,
        vacuum,normalized,ridge,div_eq_mul_inv,← sq,inv_pow,add_comm (x j),mul_comm]

include e f in
theorem centered_profile (x : A → ℤ) (u : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val)
    (nz : shapeMean β k C.toContour ≠ 0) :
    LinkRP.formPositive (fun i j => normalized β k C (x i+x j) - 1) :=
  center (vacuum_profile C e f x u nz)

#print axioms columns
#print axioms weights
#print axioms vacuum_profile
#print axioms centered_profile
end YMCS.Torus.WilsonLoop.Profile
