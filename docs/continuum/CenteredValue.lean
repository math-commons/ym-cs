import CenteredSums
import WilsonSlopeValue
import FixedCubeMatching
/-!
# Evaluation of the centered model including the Wilson normalization
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

open YMCS.Torus.ParityClover.Grid
open YMCS.Terminal.Band.Scale

lemma prediction (g : ℝ) (h : 2 ≤ n) (v : n+2 ≤ N) :
    Odd.prediction g N n =
      6 * (-magnitude N n) * (g * (1/π) / 4 * Odd.kernel N n) := by
  rw [Odd.six g (by omega) (by omega),Odd.response,slope_value]
  have w := congrArg Complex.re (Fourier.cov_xx h v)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.neg_re,Complex.ofReal_re] at w
  rw [w]

theorem joint_value (g : ℝ) :
    Tendsto (fun a => Odd.prediction g (side a) a.2) atTop (𝓝 (predictedOdd g)) := by
  have p := (magnitude_limit.neg.const_mul 6).mul
    (odd_kernel_limit.const_mul (g*(1/π)/4))
  rw [show 6 * -(1/(4*π)) * (g * (1/π) / 4 * (1/(4*π))) = predictedOdd g by
    unfold predictedOdd; field_simp; ring] at p
  refine p.congr' ?_
  filter_upwards [both] with a h
  have m : 2*a.2 ≤ side a := Nat.mul_le_mul_right _ h.1
  exact (prediction g h.2 (by omega : a.2+2 ≤ side a)).symm

theorem centered_value (g : ℝ) (v l : ℕ+) (hl : 2 ≤ l.val) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      |model (separationIndex v l u) g (meshIndex l w) - predictedOdd g| < ε := by
  intro ε hε
  obtain ⟨⟨D,n⟩,h⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (joint_value g) ε hε)
  filter_upwards [(short_separation hl v).eventually (eventually_ge_atTop
    (⟨D+1,by omega⟩ : ℕ+))] with u hu
  filter_upwards [(fine_mesh hl).eventually (eventually_ge_atTop n)] with w hw
  change D+1 ≤ (separationIndex v l u).val at hu
  have b := h (8*(separationIndex v l u).val,gap (meshIndex l w))
    (show D ≤ 8*(separationIndex v l u).val ∧ n ≤ gap (meshIndex l w) from
      ⟨by omega,by unfold gap; omega⟩)
  rw [Real.dist_eq] at b
  exact b

#print axioms joint_value
#print axioms centered_value

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
