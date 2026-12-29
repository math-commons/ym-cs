import CutScore

/-!
# A common potential from a directional bound on the integrated score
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


def firstMoment (p : ι → ℝ) (G : ι → E → E) (f u : E) :=
  ∑ i, p i * (⟪f,G i u⟫_ℂ).re

def secondMoment (p : ι → ℝ) (G : ι → E → E) (u : E) :=
  ∑ i, p i * ‖G i u‖^2

def Homogeneous (G : ι → E → E) :=
  ∀ i (x : E) (t : ℝ), G i ((t:ℂ) • x) = (t:ℂ) • G i x

lemma first_scale (a : Homogeneous G) (f u : E) (t : ℝ) :
    firstMoment p G f ((t:ℂ) • u) = t * firstMoment p G f u := by
  simp only [firstMoment,a _,inner_smul_right,Complex.re_ofReal_mul,
    mul_left_comm (p _),mul_sum]

lemma second_scale (a : Homogeneous G) (u : E) (t : ℝ) :
    secondMoment p G ((t:ℂ) • u) = t^2 * secondMoment p G u := by
  simp only [secondMoment,a _,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_left_comm (p _),mul_sum]

/-- Arbitrary normalization of the proposed solution is harmless.
Only one angle estimate for each direction outside the trial subspace is needed. -/
theorem angle_comparison (h : Law p) (a : Homogeneous G) (j : 0 < δ)
    (b : ∀ f, R f = 0 → f ≠ 0 → ∃ u, 0 < firstMoment p G f u ∧
      δ * ‖f‖^2 * secondMoment p G u ≤ firstMoment p G f u ^ 2) :
    Comparison p G R δ 0 := by
  refine ⟨h,j,fun f z => ?_⟩
  by_cases l : f = 0
  · refine ⟨(0:ℂ) • f,?_⟩
    have t (i : ι) : G i ((0:ℂ) • f) = 0 := by simpa using a i f 0
    simp [l,show ∀ i, G i 0 = 0 from fun i => by simpa using t i]
  obtain ⟨u,k,v⟩ := b f z l
  let m := firstMoment p G f u
  let r := ‖f‖^2 / m
  refine ⟨(r:ℂ) • u,?_,?_⟩
  · change _ ≤ firstMoment p G f _
    rw [first_scale a,sub_zero,one_mul,show r * firstMoment p G f u = ‖f‖^2 from
      div_mul_cancel₀ _ k.ne']
  change δ * secondMoment p G _ ≤ _
  rw [second_scale a]
  unfold r m
  rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (pow_pos k _)]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg ‖f‖)]

theorem complement_comparison (h : Law p) (a : Homogeneous G) (j : 0 < δ)
    (b : ∀ f, R f = 0 → δ*‖f‖^2 ≤ firstMoment p G f f)
    (c : ∀ f, R f = 0 → secondMoment p G f ≤ firstMoment p G f f) :
    Comparison p G R δ 0 := by
  apply angle_comparison h a j
  intro f z k
  have u := mul_pos j (pow_pos (norm_pos_iff.mpr k) 2)
  refine ⟨f,u.trans_le (b f z),?_⟩
  rw [sq (firstMoment p G f f)]
  exact (mul_le_mul_of_nonneg_left (c f z) u.le).trans
    (mul_le_mul_of_nonneg_right (b f z) (u.trans_le (b f z)).le)

#print axioms first_scale
#print axioms second_scale
#print axioms angle_comparison
#print axioms complement_comparison

end YMCS.Five.Exterior.Slab.Integrated
