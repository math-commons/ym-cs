import ParityCloverTangent
/-!
# The odd part of the normalized Wilson density

At fixed bare coupling the real gauge factor tends to one. Along
the perturbative scaling β = 1/t² it gives the full Maxwell weight.
These are pointwise limits on a fixed finite lattice.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
variable {N : Shape} {U : ℝ → Field N} {A : Fields N}
open YMCS.Variation
open scoped ContDiff

def relative (U : Field N) := determinant 1 U / determinant 1 (1:Field N)

theorem odd_limit (A : Fields N) :
    Tendsto (fun t => (relative (Wilson.path A t)).im / t^2) (𝓝[≠] 0)
      (𝓝 (Wilson.quadratic N A)) := by
  let q := Wilson.coordinates A
  have a := Wilson.coordinates_smooth A
  have b := Wilson.coordinates_zero A
  have g : ContDiffAt ℝ ω Wilson.odd (q 0) := by
    rw [show q 0 = 0 from b]; exact Wilson.odd_smooth
  have z : (Wilson.odd ∘ q) 0 = 0 := by
    simp only [q,Function.comp_apply,b,Wilson.odd,Wilson.ratio_zero,Complex.one_im]
  have d : D₁ (Wilson.odd ∘ q) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [comp₁ a g,b,Wilson.odd_stationary]
    rfl
  have l := Wilson.second_limit (g.comp _ a) z d
  have w : D₁ (Wilson.coordinates A) 0 1 = Wilson.pack N A := by
    rw [D₁,(Wilson.coordinates_deriv A).hasFDerivAt.fderiv]
    simp
  rw [comp₂ a g,b,Wilson.odd_stationary,w,_root_.zero_apply,zero_add] at l
  apply l.congr'
  filter_upwards [(Wilson.path_lift A).filter_mono nhdsWithin_le_nhds] with t h
  simp only [Function.comp_apply,Wilson.odd,Wilson.ratio,q,h,relative]

def freeWeight (A : Fields N) := Real.exp (-(bareForm 1 (vel (asSpace A))/2))

theorem gauge_scaling (A : Fields N) :
    Tendsto (fun t : ℝ => gauge (t^2)⁻¹ (Wilson.path A t)) (𝓝[≠] 0) (𝓝 (freeWeight A)) := by
  have h := (compact_wilson (path_tangent A) zero_lt_one).div_const 2
  apply (h.neg.rexp).congr'
  filter_upwards with t
  unfold Torus.gauge
  congr 2
  simp only [div_eq_mul_inv]
  ring

theorem gauge_fixed (β : ℝ) (A : Fields N) :
    Tendsto (fun t : ℝ => gauge β (Wilson.path A t)) (𝓝[≠] 0) (𝓝 1) := by
  have e : energy (1:Field N) = 0 := by simp [energy,Torus.face]
  have h := energy_continuous.continuousAt.tendsto.comp (identity_limit (path_tangent A))
  have d := (h.const_mul β).neg.rexp
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [Function.comp_def,e,mul_zero,neg_zero,Real.exp_zero,Torus.gauge] using d

#print axioms odd_limit
#print axioms gauge_scaling
#print axioms gauge_fixed
end YMCS.Curvature.Block.Clover
end
