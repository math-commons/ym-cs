import ExponentialRoot

open Filter Finset Real
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {I E Y : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Y] {P : I → Y} {A : Vec I E →ₗ[ℝ] Vec I E}
    {m K γ B L α θ : ℝ}

/-- An absolute row test, with arbitrary unit inputs in each column. -/
def Moment (P : I → Y) (A : Vec I E →ₗ[ℝ] Vec I E) (γ B : ℝ) : Prop :=
  ∀ i (x : Vec I E) (u : ℝ), (∀ j, ‖x j‖ ≤ exp (γ * dist (P i) (P j)) * u) →
    ‖(A x) i‖ ≤ B * u

theorem moment_step (a : Moment P A γ B) (k : 0 < K) :
    Moment P (step A K) γ (1 + K⁻¹ * B) := by
  intro i x u t
  rw [step,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,PiLp.sub_apply,
    PiLp.smul_apply,add_mul,one_mul,mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa using t i
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr k)]
    exact mul_le_mul_of_nonneg_left (a i x u t) (inv_pos.mpr k).le

variable [DecidableEq I]

theorem moment_power (w : Moment P (step A K) γ B) (g : 0 < γ) (d : 0 ≤ B)
    (i j : I) (x : E) (n : ℕ) :
    ‖((step A K ^ n) (PiLp.single 2 j x)) i‖ ≤
      exp (-γ * dist (P i) (P j)) * (B^n * ‖x‖) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    by_cases b : i = j
    · subst i; simp
    · rw [PiLp.single_apply,if_neg b,norm_zero]; positivity
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc,mul_left_comm _ B]
    apply w
    intro f
    refine (ih f).trans ?_
    rw [← mul_assoc (exp (γ * dist (P i) (P f))),← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (dist_triangle (P i) (P f) (P j)) g.le]

/-- The two estimates meet at distance n L for the nth power.
No smallness restriction on the exponential row constant B. -/
structure SplitRate (m K γ B L α θ : ℝ) : Prop where
  pos : 0 < α
  le : 2 * α ≤ γ
  lo : 0 ≤ θ
  hi : θ < 1
  near : exp (2*α*L) * rate m K ≤ θ
  far : exp ((2*α-γ)*L) * B ≤ θ

theorem choose_split (p : 0 < m) (k : 0 < K) (g : 0 < γ) (B : ℝ) :
    ∃ L α θ, SplitRate m K γ B L α θ := by
  let L := B / γ
  let f := fun a : ℝ => max 0 (max (exp (2*a*L) * rate m K) (exp ((2*a-γ)*L) * B))
  have c : Continuous f := by unfold f; fun_prop
  have b : exp (-B) * B < 1 := by
    rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
    linarith [Real.add_one_le_exp B]
  have h : f 0 < 1 := by
    unfold f
    rw [show (2*0-γ)*L = -B by unfold L; field_simp; ring]
    simp [below p k,b]
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), f a < 1 :=
    (c.continuousAt.continuousWithinAt).tendsto.eventually (gt_mem_nhds h)
  have u : ∀ᶠ a in 𝓝[>] (0:ℝ), a < γ/2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ a in 𝓝 (0:ℝ), a < γ/2 from gt_mem_nhds (half_pos g))
  obtain ⟨a,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and (e.and u)).exists
  exact ⟨L,a,f a,h₁,by linarith,le_max_left _ _,h₂,
    le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩

end YMCS.HighForm.Series
end
