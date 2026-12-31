import ParityDiffGrid
/-!
# Inverse Laplacian bound along a translated frequency stencil
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

lemma extent_cost (k : Grid L) :
    (extent k:ℝ)^2 ≤ (L:ℝ)^2 * stiffness k := by
  let a := (Shell.radius k.1:ℝ)
  let b := (Shell.radius k.2.1:ℝ)
  let c := (Shell.radius k.2.2:ℝ)
  have u : (a+b+c)^2 ≤ 16*a^2 + 16*b^2 + 16*c^2 := by
    nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg (a-b),
      sq_nonneg (b-c),sq_nonneg (a-c)]
  unfold extent stiffness denom
  push_cast
  refine u.trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (Shell.rising _) (Shell.rising _)) (Shell.rising _)

lemma extent_zero (k : Grid L) : extent k = 0 ↔ stiffness k = 0 := by
  constructor
  · intro h
    have a : k.1.val = 0 := (Shell.at_zero _).mp (by unfold extent at h; omega)
    have b : k.2.1.val = 0 := (Shell.at_zero _).mp (by unfold extent at h; omega)
    have c : k.2.2.val = 0 := (Shell.at_zero _).mp (by unfold extent at h; omega)
    simp [stiffness,denom,a,b,c,omega_zero]
  intro h
  have e := extent_cost k
  rw [h,mul_zero] at e
  have a : (extent k:ℝ) = 0 := by nlinarith
  exact_mod_cast a

namespace Sample
def laplace (i : Sample) (n : ℕ) := stiffness (i.atZ n) / i.scale^2

lemma laplace_zero (i : Sample) (n : ℕ) : laplace i n = 0 ↔ extent (i.atZ n) = 0 := by
  rw [laplace,div_eq_zero_iff,extent_zero,or_iff_left (pow_ne_zero _ i.scale_pos.ne')]

lemma laplace_local (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, laplace i n = 0 → |span i| ≤ C := by
  refine ⟨n+1,by positivity,fun i h => ?_⟩
  rw [abs_of_pos i.span_pos,span]
  have a := (shift_extent i.k n).2
  have b := (laplace_zero i n).mp h
  unfold atZ at b
  exact_mod_cast (show extent i.k + 1 ≤ n + 1 by omega)

theorem laplace_reciprocal : Bounded (fun i n => (laplace i n)⁻¹) := by
  intro n
  refine ⟨((n:ℝ)+2)^2,by positivity,fun i => ?_⟩
  change |(laplace i n)⁻¹| ≤ _
  by_cases h : laplace i n = 0
  · rw [h,inv_zero,abs_zero]
    positivity
  have a : 1 ≤ (extent (i.atZ n):ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (laplace_zero i n).mpr h)
  have b : i.span ≤ ((n:ℝ)+2) * extent (i.atZ n) := by
    have g : (extent i.k:ℝ) ≤ (extent (i.atZ n):ℝ) + n := by
      exact_mod_cast (shift_extent i.k n).2
    rw [span]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have c := extent_cost (i.atZ n)
  have d : 0 < stiffness (i.atZ n) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by nlinarith only [a]) c) (sq_nonneg _)
  rw [laplace,inv_div,abs_of_pos (div_pos (pow_pos i.scale_pos _) d),div_le_iff₀ d,
    scale,div_pow,div_le_iff₀ (pow_pos i.size_pos _)]
  refine (pow_le_pow_left₀ i.span_pos.le b 2).trans ?_
  rw [mul_pow,mul_assoc,mul_comm (stiffness _)]
  exact mul_le_mul_of_nonneg_left c (sq_nonneg _)

end Sample

#print axioms extent_cost
#print axioms Sample.laplace_local
#print axioms Sample.laplace_reciprocal
end YMCS.Curvature.Block.Wilson.Differences
end
