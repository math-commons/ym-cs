import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card

/-!
# Deleting one index from the fluctuation integral

This is a normed-ring form of the deletion bound of Chapter 3. The set
of indices in a box is finite. An arbitrary type of connected components
is allowed. The hypotheses are a disjoint-component recursion and an
absolute weighted activity estimate. In particular one does not assume a
bound on the partition function away from zero or the existence of its
logarithm. The power majorant also applies to weighted coefficient rings.
-/

open Finset
open scoped Ring

namespace YMCS.Deletion

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
  {ι κ : Type*} [DecidableEq ι]

/-- A local inverse. The estimate on its norm uses only the triangle
inequality after establishing invertibility by a geometric series. -/
theorem local_inverse {z : R} (small : ‖z-1‖ ≤ 1/2) :
    IsUnit z ∧ ‖z⁻¹ʳ‖ ≤ 2 := by
  have h : ‖1-z‖ < 1 := by rw [norm_sub_rev]; linarith
  have unit : IsUnit z := by simpa using isUnit_one_sub_of_norm_lt_one h
  refine ⟨unit, ?_⟩
  have bound := (norm_mul_le (z-1) z⁻¹ʳ).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [sub_mul, Ring.mul_inverse_cancel z unit, one_mul, norm_sub_rev] at bound
  have tri := norm_sub_norm_le z⁻¹ʳ (1 : R)
  rw [norm_one] at tri
  linarith

/-- S c is the support of c. a A x c vanishes unless the support
is contained in A and contains x. It is enough that the corresponding
deletion identity holds, as recorded here. -/
structure Data (ι κ R : Type*) [DecidableEq ι] [NormedCommRing R] where
  Z : Finset ι → R
  S : κ → Finset ι
  a : Finset ι → ι → κ → R
  δ : ℝ
  small : δ ≤ 1/2
  empty : Z ∅ = 1
  step (A : Finset ι) (x : ι) (hx : x ∈ A) :
    HasSum (fun c => a A x c * Z (A.erase x \ S c)) (Z A - Z (A.erase x))
  row (A : Finset ι) (x : ι) (hx : x ∈ A) :
    ∃ r : ℝ, r ≤ δ ∧ HasSum (fun c => ‖a A x c‖ * 2 ^ (S c).card) r

namespace Data

variable (D : Data ι κ R)

/-- The multi-site deletion estimate follows from one-site inverse
bounds and is used on a strictly smaller index set at each step. -/
def Stable (A : Finset ι) : Prop :=
  IsUnit (D.Z A) ∧
    ∀ B : Finset ι, ‖D.Z (A \ B) * (D.Z A)⁻¹ʳ‖ ≤ 2 ^ B.card

omit [NormOneClass R] [CompleteSpace R] in
theorem step_small {A : Finset ι} {x : ι} (hx : x ∈ A) (prev : D.Stable (A.erase x)) :
    ‖D.Z A * (D.Z (A.erase x))⁻¹ʳ - 1‖ ≤ D.δ := by
  obtain ⟨r, hr, hs⟩ := D.row A x hx
  have h := (D.step A x hx).mul_right (D.Z (A.erase x))⁻¹ʳ
  rw [sub_mul, Ring.mul_inverse_cancel _ prev.1] at h
  refine (h.norm_le_of_bounded hs ?_).trans hr
  intro c
  rw [mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (prev.2 (D.S c)) (norm_nonneg _))

/-- No factors raised to the volume enter the ratio of two partitions
which differ on a fixed set of sites. -/
theorem stable (A : Finset ι) : D.Stable A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have localStep (x : ι) (hx : x ∈ A) :
        IsUnit (D.Z A) ∧ ‖D.Z (A.erase x) * (D.Z A)⁻¹ʳ‖ ≤ 2 := by
      have prev := ih _ (erase_ssubset hx)
      let z := D.Z A * (D.Z (A.erase x))⁻¹ʳ
      have heq : D.Z A = z * D.Z (A.erase x) := by
        dsimp [z]
        rw [mul_assoc, Ring.inverse_mul_cancel _ prev.1, mul_one]
      obtain ⟨hu, hb⟩ := local_inverse ((D.step_small hx prev).trans D.small)
      rw [heq, Ring.inverse_mul (Or.inr prev.1), ← mul_assoc, Ring.mul_inverse_cancel _ prev.1,
        one_mul]
      exact ⟨hu.mul prev.1, hb⟩
    have unit : IsUnit (D.Z A) := by
      rcases A.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · rw [he, D.empty]; exact isUnit_one
      · exact (localStep x hx).1
    refine ⟨unit, ?_⟩
    intro B
    by_cases hd : Disjoint A B
    · rw [sdiff_eq_self_of_disjoint hd, Ring.mul_inverse_cancel _ unit, norm_one]
      exact one_le_pow₀ (by norm_num)
    obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp hd
    have prev := ih _ (erase_ssubset hx)
    have set_eq : A \ B = A.erase x \ B.erase x := by
      ext y
      by_cases h : y = x
      · subst y; simp [hy]
      · simp [h]
    have factor : D.Z (A \ B) * (D.Z A)⁻¹ʳ =
        (D.Z (A.erase x \ B.erase x) * (D.Z (A.erase x))⁻¹ʳ) *
        (D.Z (A.erase x) * (D.Z A)⁻¹ʳ) := by
      rw [set_eq, mul_assoc, ← mul_assoc (D.Z (A.erase x))⁻¹ʳ,
        Ring.inverse_mul_cancel _ prev.1, one_mul]
    rw [factor, ← card_erase_add_one hy, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (prev.2 _) (localStep x hx).2
      (norm_nonneg _) (by positivity))

theorem ratio {A : Finset ι} {x : ι} (hx : x ∈ A) :
    ‖D.Z A * (D.Z (A.erase x))⁻¹ʳ - 1‖ ≤ D.δ :=
  D.step_small hx (D.stable _)

end Data

omit [CompleteSpace R] in
/-- Absolute majorant for the logarithm chosen by its series at 1.
This statement only involves the norm of powers and also works when
the ring has no division by natural numbers. -/
theorem log_bound {w : R} {δ : ℝ} (h : ‖w‖ ≤ δ) (hs : δ ≤ 1/2) :
    Summable (fun n : ℕ => ‖w^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖w^(n+1)‖ / (n+1 : ℝ) ≤ 2*δ := by
  have hδ : 0 ≤ δ := (norm_nonneg w).trans h
  have term (n : ℕ) : ‖w^(n+1)‖ / (n+1 : ℝ) ≤ (1/2 : ℝ)^n * δ := by
    refine (div_le_self (norm_nonneg _) (by simp)).trans ?_
    refine (norm_pow_le w _).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.trans hs) _) h
      (norm_nonneg _) (by positivity)
  have geom := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_right δ
  have H := Summable.of_nonneg_of_le (fun n => by positivity) term geom
  refine ⟨H, (H.tsum_le_tsum term geom).trans_eq ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- This is the volume-independent part of the log estimate at one
specified index. -/
theorem rooted_log (D : Data ι κ R) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    let w := D.Z A * (D.Z (A.erase x))⁻¹ʳ - 1
    IsUnit (D.Z A) ∧ Summable (fun n : ℕ => ‖w^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖w^(n+1)‖ / (n+1 : ℝ) ≤ 2*D.δ :=
  ⟨(D.stable A).1, log_bound (D.ratio hx) D.small⟩

end YMCS.Deletion
