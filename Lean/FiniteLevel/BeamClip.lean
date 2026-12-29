import BeamChord
/-!
# Clipping backward exponentials at unit ratio uniformly in the eigenvalues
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


variable {u v : ℝ} {n j : ℕ}
abbrev Band := Set.Icc (0:ℝ) 1

def clip (a : 0 ≤ u) (b : 0 ≤ v) : Band :=
  ⟨min (u/v) 1,le_min (div_nonneg a b) zero_le_one,min_le_right _ _⟩

lemma unscale (h : j ≤ n) (p : 0 < v) :
    v^n * (u/v)^j = u^j * v^(n-j) := by
  have e : v^n = v^(n-j) * v^j := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [e,div_pow,mul_assoc,mul_div_cancel₀ _ (pow_pos p j).ne',mul_comm]

lemma clip_error (a : 0 ≤ u) (b : 0 ≤ v) (h : j ≤ n) :
    0 ≤ u^j * v^(n-j) - v^n * (clip a b).val^j ∧
    n * (u^j * v^(n-j) - v^n * (clip a b).val^j) ≤ j * u^n := by
  rcases b.eq_or_lt with e | z
  · subst v
    by_cases w : n=0
    · subst n; have : j=0 := by omega
      simp [this]
    rw [zero_pow w,zero_mul,sub_zero]
    rcases h.eq_or_lt with rfl | q
    · simp [pow_nonneg a]
    simp [zero_pow (Nat.sub_pos_of_lt q).ne',show 0 ≤ (j:ℝ)*u^n by positivity]
  change 0 ≤ _ - v^n * (min (u/v) 1)^j ∧ _ * (_ - v^n * (min (u/v) 1)^j) ≤ _
  rcases le_total u v with l | l
  · rw [min_eq_left ((div_le_one z).mpr l),unscale h z,sub_self,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  rw [min_eq_right ((one_le_div z).mpr l),one_pow,mul_one]
  have p := z.trans_le l
  have c := div_nonneg b a
  have d := (div_le_one p).mpr l
  have e := unscale (u:=v) (Nat.sub_le n j) p
  rw [Nat.sub_sub_self h,mul_comm (v^_)] at e
  have f := unscale (u:=v) (le_refl n) p
  rw [Nat.sub_self,pow_zero,mul_one] at f
  rw [← e,← f,← mul_sub]
  refine ⟨mul_nonneg (pow_nonneg a n) (sub_nonneg.mpr
    (pow_le_pow_of_le_one c d (Nat.sub_le _ _))),?_⟩
  rw [mul_left_comm]
  have t := (chord c d h).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (sub_le_self _ (pow_nonneg c n)))
  exact (mul_le_mul_of_nonneg_left t (pow_nonneg a n)).trans_eq (mul_comm _ _)

#print axioms clip_error

end Beam
end YMCS.Torus.WilsonLoop.Time
