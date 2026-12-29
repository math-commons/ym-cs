import MirrorPair
/-!
# A volume-exponential lower bound on the modulus throughout the admissible region
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

open Matrix
open scoped Matrix.Norms.L2Operator

lemma roots_sq (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ Real.sqrt 2) :
    ‖s.prod‖ ^ 2 ≤ (2:ℝ)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons,norm_mul,mul_pow,Multiset.card_cons,pow_succ' (2:ℝ) s.card]
    exact mul_le_mul ((Real.le_sqrt (norm_nonneg z) (by norm_num)).mp (h z (by simp)))
      (ih fun a e => h _ (Multiset.mem_cons_of_mem e)) (sq_nonneg _) (by norm_num)

lemma inverse_det {U : Field N} (a : Cap (1/30) U) :
    ‖((dirac U)⁻¹).det‖ ^ 2 ≤ (2:ℝ)^Fintype.card (State N) := by
  let B := (dirac U)⁻¹
  have e (z : ℂ) (p : z ∈ B.charpoly.roots) : ‖z‖ ≤ Real.sqrt 2 :=
    (spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp p))).trans (inverse_norm a)
  have h := roots_sq _ e
  rw [← Matrix.det_eq_prod_roots_charpoly,
    ← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
    B.charpoly_natDegree_eq_dim] at h
  exact h

lemma floor_base {U : Field N} (a : Cap (1/30) U) :
    ((2:ℝ)^Fintype.card (State N))⁻¹ ≤ ‖(dirac U).det‖ ^ 2 := by
  have h := inverse_det a
  rw [det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,inv_pow] at h
  exact (inv_le_comm₀ (by positivity) (pow_pos (norm_pos_iff.mpr (cap_unit a).ne_zero) _)).mpr h

lemma floor_level {U : Field N} (a : Cap (1/30) U) (k : ℤ) :
    exp (-(4*k.natAbs*log 2) * BulkFree.volume N) ≤ ‖determinant k U‖ ^ 2 := by
  have t := BulkFree.size_volume N
  unfold BulkFree.size at t
  have e := pow_le_pow_left₀ (by positivity) (floor_base a) k.natAbs
  rw [show -(4*k.natAbs*log 2) * BulkFree.volume N =
    k.natAbs * (-((Fintype.card (State N):ℝ) * log 2)) by rw [t]; ring,
    Real.exp_nat_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  unfold determinant
  rw [norm_pow,pow_right_comm]
  split
  · rw [norm_star]
    exact e
  exact e

#print axioms roots_sq
#print axioms inverse_det
#print axioms floor_base
#print axioms floor_level

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
