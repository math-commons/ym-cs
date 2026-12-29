import CutLaw
import SliceBand

/-!
# A conditional operator estimate for complex fermionic slabs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B : Type} [AddCommGroup B] [Module ℂ B]
  {S : E →L[ℂ] E} {J : E → H} {R : E →ₗ[ℂ] B}
  {δ q d a b c M t L : ℝ} {r : ℕ}
variable {ι : Type} [Fintype ι] {p a₀ : ι → ℝ} {G : ι → E → E}
    {C : ι → E → H} {η : ℝ}

/-- For each tested f, choose one potential shared by all cuts.
The first moment condition is stable under a relative pairing error. -/
structure Comparison (p : ι → ℝ) (G : ι → E → E) (R : E →ₗ[ℂ] B) (δ η : ℝ) : Prop where
  law : Law p
  margin : 0 < δ
  solve : ∀ f, R f = 0 → ∃ u : E,
    (1-η)*‖f‖^2 ≤ ∑ x, p x * (⟪f,G x u⟫_ℂ).re ∧
    δ * (∑ x, p x * ‖G x u‖^2) ≤ ‖f‖^2

theorem Comparison.residual (s : Comparison p G R δ η) (f : E) (h : R f = 0) :
    ∃ u : E, ∑ x, p x * ‖f - (δ:ℂ) • G x u‖^2 ≤ (1-δ*(1-2*η))*‖f‖^2 := by
  obtain ⟨u,k,t⟩ := s.solve f h
  refine ⟨u,?_⟩
  have l (x : ι) :
      p x * ‖f - (δ:ℂ) • G x u‖^2 = p x * ‖f‖^2 -
        2*δ*(p x * (⟪f,G x u⟫_ℂ).re) + δ^2*(p x*‖G x u‖^2) := by
    rw [norm_sub_sq (𝕜:=ℂ),norm_smul,inner_smul_right]
    simp only [RCLike.re_to_complex,Complex.re_ofReal_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  simp only [l,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,s.law.total]
  linarith only [mul_le_mul_of_nonneg_left k s.margin.le,mul_le_mul_of_nonneg_left t s.margin.le]

/-- A contraction C retains the expensive directions at a cut. The
score vanishes after applying C. The term a allows a nonzero remainder. -/
structure LocalCost (p : ι → ℝ) (G : ι → E → E) (S : E →L[ℂ] E)
    (C : ι → E → H) (a b : ℝ) : Prop where
  nn : 0 ≤ b
  height : ∀ f, (⟪f,S f⟫_ℂ).re ≤ a*‖f‖^2 + b * ∑ x, p x * ‖C x f‖^2
  cheap : ∀ x (f u : E) (t : ℝ), ‖C x f‖ ≤ ‖f - (t:ℂ) • G x u‖

omit [InnerProductSpace ℂ H] in
theorem LocalCost.restrict (w : LocalCost p G S C a b) (s : Comparison p G R δ η) :
    Restricted S R (a+b*(1-δ*(1-2*η))) := by
  intro f e
  obtain ⟨u,k⟩ := s.residual f e
  have v : ∑ x, p x * ‖C x f‖^2 ≤ (1-δ*(1-2*η))*‖f‖^2 :=
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (w.cheap x f u δ) _) (s.law.pos x)).trans k
  rw [add_mul,mul_assoc b]
  exact (w.height f).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left v w.nn))

lemma annihilation {K : E →L[ℂ] H} {U : E → E}
    (a : ∀ x, ‖K x‖ ≤ ‖x‖) (z : ∀ u, K (U u) = 0) (f u : E) (t : ℝ) :
    ‖K f‖ ≤ ‖f - (t:ℂ) • U u‖ := by
  simpa only [map_sub,map_smul,z,smul_zero,sub_zero] using a (f - (t:ℂ) • U u)

#print axioms Comparison.residual
#print axioms LocalCost.restrict
#print axioms annihilation

end YMCS.Five.Exterior.Slab.Integrated
