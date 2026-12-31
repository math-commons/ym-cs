import ParityCloverTangent
/-!
# The stripped clover tensor at second order

The four leaves, the factor 1/(8i) and the trace normalization
combine to the Euclidean product of two three-color averaged curls.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
variable {N : Shape} {U : ℝ → Field N} {A : Fields N}

def leading (A : Fields N) (x : Site N) (p : Label) : ℝ :=
  ∑ c, flux A x p.val.1 c * flux A x p.val.2 c

lemma trace_lie (a b : Axis → ℝ) :
    (lie a * lie b).trace = -2 * (↑(∑ c, a c * b c) : ℂ) := by
  change (algebra a * algebra b).trace = _
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [algebra]
  ring_nf
  simp [Complex.I_sq]
  ring

variable (p : atIdentity U (vel (asSpace A)))
include p

theorem clover_limit (x : Site N) (i : Axis) (u v : Torus.Color) :
    Tendsto (fun r : ℝ => clover (U r) x i u v / (r:ℂ)) (𝓝[≠] 0)
      (𝓝 (-Complex.I * lie (flux A x i) u v)) := by
  have h := (tendsto_finsetSum univ (fun s _ => tendsto_finsetSum univ (fun t _ =>
    leaf_limit p x (i+1) (i+2) s t u v))).const_mul (8 * Complex.I)⁻¹
  simp only [← Finset.sum_div,← mul_div_assoc,← Finset.mul_sum] at h
  simp only [clover,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,flux,map_smul,map_sum,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  convert h using 2
  rw [_root_.mul_inv_rev,Complex.inv_I]
  ring

theorem Y_limit (β : ℝ) (x : Site N) (e : Label) :
    Tendsto (fun r : ℝ => Y β (U r) x e / (r:ℂ)^2) (𝓝[≠] 0)
      (𝓝 ((β:ℂ) * (leading A x e:ℂ))) := by
  have h := (tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ =>
    (clover_limit p x e.val.1 i j).mul (clover_limit p x e.val.2 j i)))).const_mul
    ((β:ℂ) / 2)
  have z (a b : ℂ) : -Complex.I * a * (-Complex.I * b) = -(a*b) := by
    linear_combination a * b * Complex.I_sq
  simp only [div_mul_div_comm,← sq,z,sum_neg_distrib] at h
  simp only [← sum_div,← mul_div_assoc] at h
  have k := trace_lie (flux A x e.val.1) (flux A x e.val.2)
  change _ = -2 * (leading A x e:ℂ) at k
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply] at k
  rw [k,show (β:ℂ) / 2 * -(-2 * (leading A x e:ℂ)) = (β:ℂ) * (leading A x e:ℂ)
    by ring] at h
  exact h

#print axioms trace_lie
#print axioms clover_limit
#print axioms Y_limit
end YMCS.Curvature.Block.Clover
end
