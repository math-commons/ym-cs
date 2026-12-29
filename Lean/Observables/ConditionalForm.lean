import ConditionalSlab

/-!
# A conditional Poincaré inequality on the cut amplitude

Project on the output side of a factorization T = A* A. The coarse
and fluctuation squares then add without an estimate of the cross term.
The energy bound is required only on the kernel of the trial map. A
relative error proportional to the full quadratic form is allowed.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {ι : Type} [Fintype ι] {p : ι → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B : Type} [AddCommGroup B] [Module ℂ B]
  {A : E →L[ℂ] H} {P : H →L[ℂ] H} {T : E →L[ℂ] E} {R : E →ₗ[ℂ] B}
  {C d a h x q L t M : ℝ} {r : ℕ}

/-- Pythagoras in a finite fibre. -/
theorem fibre_variance (p : ι → ℝ) (y : ι → H) (v : H) (s : ∑ i, p i = 1)
    (m : ∑ i, (p i : ℂ) • y i = v) :
    ∑ i, p i * ‖y i‖^2 = ‖v‖^2 + ∑ i, p i * ‖y i - v‖^2 := by
  have e : ∑ i, p i * Complex.re ⟪v,y i⟫_ℂ = ‖v‖^2 := by
    have g := congrArg (fun z => Complex.re ⟪v,z⟫_ℂ) m
    simpa only [inner_sum,inner_smul_right,Complex.re_sum,Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,Complex.ofReal_re] using g
  have l (i : ι) : p i * ‖y i - v‖^2 =
      p i * ‖y i‖^2 - 2 * (p i * Complex.re ⟪v,y i⟫_ℂ) + p i * ‖v‖^2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  simp_rw [l]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,e,← sum_mul,s]
  ring

lemma output_projection (u : H) (z : Sym P) (j : ∀ v, P (P v) = P v) :
    ‖u‖^2 = ‖P u‖^2 + ‖u - P u‖^2 := by
  have g : ⟪P u,u-P u⟫_ℂ = 0 := by rw [z,map_sub,j,sub_self,inner_zero_right]
  have l := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ g
  rw [add_sub_cancel] at l
  simpa only [sq] using l

structure ConditionalForm (T : E →L[ℂ] E) (R : E →ₗ[ℂ] B) (A : E →L[ℂ] H)
    (P : H →L[ℂ] H) (energy : E → ℝ) (h C d a : ℝ) : Prop where
  factor : ∀ u, Complex.re ⟪u,T u⟫_ℂ = ‖A u‖^2
  sym : Sym P
  proj : ∀ v, P (P v) = P v
  price : 0 ≤ C
  absorb : C*a < 1
  retained : ∀ u, R u = 0 → ‖P (A u)‖^2 ≤ h * ‖u‖^2
  poincare : ∀ u, R u = 0 → ‖A u - P (A u)‖^2 ≤ C * energy u
  derivative : ∀ u, R u = 0 → energy u ≤ d * ‖u‖^2 + a * ‖A u‖^2

variable {energy : E → ℝ}

theorem ConditionalForm.bound (e : ConditionalForm T R A P energy h C d a) :
    Restricted T R ((h+C*d)/(1-C*a)) := by
  intro u z
  rw [e.factor,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr e.absorb)]
  linarith only [output_projection (A u) e.sym e.proj,e.retained u z,
    (e.poincare u z).trans (mul_le_mul_of_nonneg_left (e.derivative u z) e.price)]

theorem ConditionalForm.exclusion [FiniteDimensional ℂ B]
    (e : ConditionalForm T R A P energy h C d a) (k : Module.finrank ℂ B ≤ r)
    {v : Fin (r+1) → E} {l : Fin (r+1) → ℝ}
    (w : Orthonormal ℂ v) (g : ∀ i, T (v i) = (l i : ℂ) • v i)
    (u : ∀ i, x ≤ l i) (b : h+C*d ≤ (1-C*a)*L*q) : x ≤ L*q := by
  refine (minmax k e.bound w g u).trans ((div_le_iff₀ (sub_pos.mpr e.absorb)).mpr ?_)
  linarith only [b]

variable {W : E →L[ℂ] H} {V : H →L[ℂ] E}

/-- To estimate the retained form, test the adjoint on the retained
subspace orthogonal to the trial vectors. -/
theorem adjoint_retained (hn : 0 ≤ h) (v : ∀ u z, ⟪W u,z⟫_ℂ = ⟪u,V z⟫_ℂ)
    (b : ∀ u, R u = 0 → ‖V (W u)‖^2 ≤ h * ‖W u‖^2) :
    ∀ u, R u = 0 → ‖W u‖^2 ≤ h * ‖u‖^2 := by
  intro u z
  have l : ‖W u‖^2 ≤ ‖u‖ * ‖V (W u)‖ := by
    have y := norm_inner_le_norm (𝕜:=ℂ) u (V (W u))
    rw [← v,inner_self_eq_norm_sq_to_K] at y
    simpa using y
  rcases eq_or_ne (W u) 0 with m | m
  · rw [m,norm_zero]
    exact le_trans (by norm_num : (0:ℝ)^2 ≤ 0) (mul_nonneg hn (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr m) 2)
  have y := pow_le_pow_left₀ (sq_nonneg _) l 2
  rw [mul_pow] at y
  linarith only [y,mul_le_mul_of_nonneg_left (b u z) (sq_nonneg ‖u‖)]

theorem ConditionalForm.above [FiniteDimensional ℂ B] {X : ℕ → ℝ} {f : ℝ → ℝ}
    (e : ConditionalForm T R A P energy h C d a) (k : Module.finrank ℂ B ≤ r)
    {v : Fin (r+1) → E} (w : Orthonormal ℂ v)
    (g : ∀ i, T (v i) = ((L * thermal X t i.val : ℝ) : ℂ) • v i)
    (p : HeatList f X) (z : 0 < t) (j : 0 < L)
    (b : h+C*d ≤ (1-C*a)*L*exp (-M*t)) : Above X r M := by
  apply transfer_test p z
  apply le_of_mul_le_mul_left _ j
  exact e.exclusion k w g (fun i => mul_le_mul_of_nonneg_left
    ((thermal_list p z).order (Nat.le_of_lt_succ i.isLt)) j.le) b

#print axioms fibre_variance
#print axioms output_projection
#print axioms ConditionalForm.bound
#print axioms ConditionalForm.exclusion
#print axioms adjoint_retained
#print axioms ConditionalForm.above

end YMCS.Five.Exterior.Slab
