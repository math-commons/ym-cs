import LoopCost
/-!
# A quantitative short-loop estimate in the unrestricted signed theory
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap

lemma expectation_identity {β : ℝ} {k : ℤ} (d : EvenBox N) (p : 1 ≤ β)
    (C : Contour N) :
    expectation β k (fun U => C.value U - 1) = expectation β k C.value - 1 := by
  obtain ⟨D,t⟩ := Forest.prices (by norm_num : (0:ℝ) < 1)
  have z := norm_pos_iff.mp (Near.partition_pos d t (zero_le_one.trans p) (radius N p k))
  have h : Integrable (fun U => density β k U * C.value U) (prior N) :=
    ((density_continuous β k).mul C.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold expectation
  simp_rw [mul_sub,mul_one]
  rw [integral_sub h (density_integrable β k),sub_div]
  exact congrArg (_ - ·) (div_self z)

theorem Spatial.estimate {β : ℝ} {l m n : ℕ} (C : Spatial N)
    (b : C.balanced) (a : Ready N β l m n) :
    ‖expectation β l C.value - 1‖ ≤
    (C.word.length:ℝ)^4 * (2 * radiusAt m β) +
      4 * residue (request n β) * (2^C.word.length + 1) := by
  have s := C.regular_bound (β:=β) (l:=l) a.even b (radius_pos m a.beta)
  have k := C.cost.sub (Cost.scalar N 1)
  rw [norm_one] at k
  have r := a.all _ _ k
  rw [← expectation_identity a.even a.beta.le]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add s r)

lemma Spatial.uniform {β : ℝ} {l m n L : ℕ} (C : Spatial N)
    (b : C.balanced) (a : Ready N β l m n) (u : C.word.length ≤ L) :
    ‖expectation β l C.value - 1‖ ≤
    (L:ℝ)^4 * (2 * radiusAt m β) + 4 * residue (request n β) * (2^L + 1) := by
  have h := radius_pos m a.beta
  exact (C.estimate b a).trans (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast u) 4)
      (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_right₀ (by norm_num) u) _)
      (mul_nonneg (by norm_num) (residue_nn _))))

#print axioms expectation_identity
#print axioms Spatial.estimate
#print axioms Spatial.uniform

end YMCS.Torus.WilsonLoop
