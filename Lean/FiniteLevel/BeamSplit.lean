import BeamTable
/-!
# Earlier times from a single late sample, without dividing by transfer eigenvalues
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n m d j : ℕ} {r K : ℝ}

lemma scalar_split {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (q : 0 ≤ r)
    (w : j ≤ m) (h : m*d ≤ n) :
    r^(m-j) * (u^(j*d) * v^(n-j*d)) ≤
      r^m * v^n + u^(m*d) * v^(n-m*d) := by
  have g := (Nat.mul_le_mul_right d w).trans h
  rcases le_total (u^d) (r*v^d) with l|l
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have e : u^(j*d) ≤ (r*v^d)^j := by
      rw [Nat.mul_comm j d,pow_mul]
      exact pow_le_pow_left₀ (by positivity) l j
    calc
      _ ≤ r^(m-j) * ((r*v^d)^j * v^(n-j*d)) := by gcongr
      _ = _ := by
        rw [mul_pow,← pow_mul,Nat.mul_comm d j,mul_assoc (r^j),
          ← pow_add,Nat.add_sub_of_le g,← mul_assoc,← pow_add,Nat.sub_add_cancel w]
  apply le_add_of_nonneg_of_le (by positivity)
  have f : (m-j)*d+(n-m*d)=n-j*d := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right d w
    omega
  calc
    _ = (r*v^d)^(m-j) * u^(j*d) * v^(n-m*d) := by
      rw [← f,pow_add,mul_pow,← pow_mul,Nat.mul_comm d]
      ring
    _ ≤ (u^d)^(m-j) * u^(j*d) * v^(n-m*d) := by gcongr
    _ = _ := by
      rw [← pow_mul,Nat.mul_comm d,← pow_add,← Nat.add_mul,Nat.sub_add_cancel w]

#print axioms scalar_split

end Beam
end YMCS.Torus.WilsonLoop.Time
