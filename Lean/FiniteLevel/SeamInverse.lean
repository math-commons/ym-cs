import SeamHeat
/-!
# Inversion on all shifted one-step matrices
Shift the summation origin to the requested seam. The finite sum
then selects a single term with no choice of residues.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] {q : ℕ} {H : ℤ → Matrix I I ℂ}

omit [Fintype I] in
lemma diagonal_sum (p : 0 < q) {i : ℕ} (e : i < q) (m : ℤ) (H : ℤ → Matrix I I ℂ) :
    ∑ s : Fin q, angle q (s.val*m) • twist H s (i+m) =
      if i = 0 then (q:ℂ) • H m else 0 := by
  have a (s : Fin q) : angle q (s.val*m) • twist H s (i+m) =
      angle q (s.val*(-(i:ℤ))) • H (i+m) := by
    rw [twist,smul_smul,← add]
    congr 2
    ring
  simp_rw [a]
  rw [← Finset.sum_smul,sum_angle p]
  simp only [dvd_neg,Int.natCast_dvd_natCast]
  by_cases v : i = 0
  · simp [v]
  have h : ¬ q ∣ i := fun u => Nat.not_le_of_gt e (Nat.le_of_dvd (Nat.pos_of_ne_zero v) u)
  simp [h,v]

theorem Algebra.inverse (a : Algebra q H) (m : ℤ) :
    ∑ s : Fin q, angle q (s.val*m) • block H s = H m := by
  have p : (q:ℂ) ≠ 0 := by exact_mod_cast a.width.ne'
  have v (s : Fin q) : angle q (s.val*m) • block H s =
      (q:ℂ)⁻¹ • ∑ i ∈ range q, angle q (s.val*m) • twist H s (i+m) := by
    rw [a.move s m,smul_comm,Finset.smul_sum (r:=angle q (s.val*m))]
  simp_rw [v]
  rw [← Finset.smul_sum,Finset.sum_comm]
  have e : ∑ i ∈ range q, ∑ s : Fin q, angle q (s.val*m) • twist H s (i+m) =
      (q:ℂ) • H m := by
    refine Eq.trans (sum_congr rfl (fun i b => diagonal_sum a.width (mem_range.mp b) m H)) ?_
    simp [a.width]
  rw [e,inv_smul_smul₀ p]

variable [DecidableEq I]

lemma Algebra.reassemble (a : Algebra q H) (m : ℤ) (n : ℕ) :
    ∑ s : Fin q, angle q (s.val*m) • (block H s ^ (n+1)) = H m * H 0 ^ n := by
  simp_rw [a.power,← Matrix.smul_mul]
  rw [← Matrix.sum_mul,a.inverse]

end Momentum

#print axioms Momentum.diagonal_sum
#print axioms Momentum.Algebra.inverse
#print axioms Momentum.Algebra.reassemble

end FiveBox
end YMCS.Marked.FiniteLevel
