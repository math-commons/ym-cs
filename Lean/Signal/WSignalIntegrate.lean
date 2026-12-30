import WSignalBracket
/-!
# A two-moment upper bound outside the chosen energy interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {r w c t γ B : ℝ}
    (inner : 0 < r) (outer : 0 < w)
    (a : 0 < c) (lo : c ≤ t) (hi : t ≤ 1/2)
variable {μ : FiniteMeasure ℝ} {G : ℝ → ℝ} (p : Laplace μ G)

def mass (μ : FiniteMeasure ℝ) (r w : ℝ) :=
  (μ : Measure ℝ).real (Set.Ioo (-w) (-r))

include p in
lemma mgf_shift (h : t ∈ Set.Ioo (0:ℝ) 1) :
    (∫ x : ℝ, Real.exp ((t-1/2)*x) ∂(μ:Measure ℝ)) = G (t-1/2) :=
  p.represents _ ⟨by linarith [h.1],by linarith [h.2]⟩

include p in
lemma exp_integrable (h : t ∈ Set.Ioo (0:ℝ) 1) :
    Integrable (fun x : ℝ => Real.exp ((t-1/2)*x)) (μ:Measure ℝ) :=
  p.moments (show t-1/2 ∈ interval from ⟨by linarith [h.1],by linarith [h.2]⟩)

include p in
lemma center_mass : (μ:Measure ℝ).real Set.univ = G 0 := by
  simpa only [sub_self,zero_mul,Real.exp_zero,integral_const,smul_eq_mul,mul_one] using
    mgf_shift p (Set.mem_Ioo.mpr (by norm_num : (0:ℝ)<1/2 ∧ 1/2<(1:ℝ)))

include p inner outer a lo hi in
theorem integrated :
    G (t-1/2) ≤ G 0 * Real.exp (r/2) +
      Real.exp (-w*c/2) * G (c/2-1/2) + mass μ r w * Real.exp (w/2) := by
  have q : t ∈ Set.Ioo (0:ℝ) 1 := ⟨a.trans_le lo,by linarith⟩
  have z : c/2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  have g := (exp_integrable p z).const_mul (Real.exp (-w*c/2))
  have y : Integrable (fun _ : ℝ => Real.exp (r/2)) (μ:Measure ℝ) := integrable_const _
  have e := (show Integrable (fun _ : ℝ => Real.exp (w/2)) (μ:Measure ℝ) from
    integrable_const _).indicator (measurableSet_Ioo (a:=-w) (b:=-r))
  have h := integral_mono (exp_integrable p q) ((y.add g).add e) (bracket inner outer a lo hi)
  rw [integral_add' (y.add g) e,integral_add' y g,integral_const_mul,integral_const,
    integral_indicator_const _ measurableSet_Ioo,mgf_shift p z,mgf_shift p q,center_mass p,
    smul_eq_mul,smul_eq_mul] at h
  exact h

#print axioms mass
#print axioms mgf_shift
#print axioms exp_integrable
#print axioms center_mass
#print axioms integrated
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
