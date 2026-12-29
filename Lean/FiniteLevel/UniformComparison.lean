import DepthReturn

/-!
# A single depth-independent checklist for the modulus comparison
C bounds the inverse scale change over the entire return window. All costs
are in unexponentiated units, except those already present in the data.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace YMCS.Marked.FiniteLevel.Depth
variable {N d : ℕ} {D : Data} {C : ℝ} {α E : ℕ → ℝ}

/-- Analytic inputs before iterating. Use αᵢ = ρ βᵢ, C = ℓ^d. The effective
coefficient D.err is set separately and has no effect on the integrals. -/
structure Inputs (D : Data) (N d : ℕ) (C : ℝ) (α E : ℕ → ℝ) : Prop where
  return_control : Return D N d E
  nonneg : ∀ i, i ≤ N → 0 ≤ D.T i
  start : D.M 0 ≤ 2 * D.T 0
  t : ∀ i, i < N → D.T i ≤ D.P i * D.T (i+1) + D.h i * D.M i
  z : ∀ i, i < N → ‖D.Z i - D.Z (i+1)‖ ≤ D.h i * (D.M i + D.M (i+1))
  c : (2:ℝ)^d ≤ C
  large : ∀ i, i ≤ N → 4 ≤ α i
  ratio : ∀ i, i < N → 2*α (i+1) ≤ α i
  window : ∀ i, i < N → α (D.back i) ≤ C * α (i+1)
  high : ∀ i, i < N → D.P i ≤ exp (α (i+1)/2)
  peak : ∀ i, i < N → 0 ≤ D.h i ∧ D.h i ≤ exp (-8*C*α i)
  swept : ∀ j, 0 < j → j ≤ N → E j ≤ exp (-8*C^2 * α j)
  initial : ‖D.original - D.Z 0‖ ≤ exp (-4*C*α 0) * D.T 0
  terminal_price : D.T N ≤ exp (2*C*α N) * ‖D.Z N‖
  terminal_ne : D.Z N ≠ 0

def charged (D : Data) (d : ℕ) (C : ℝ) (α : ℕ → ℝ) : Data :=
  { D with err := fun i => delayCost d * exp (-8*C^2 * α (i+1)) }

lemma Inputs.slower (s : Inputs D N d C α E) {i j : ℕ} (q : i ≤ j) (p : j ≤ N) :
    α j ≤ α i := by
  induction j with
  | zero => exact le_of_eq (congrArg α (Nat.eq_zero_of_le_zero q).symm)
  | succ j ih =>
    by_cases e : i = j+1
    · exact le_of_eq (congrArg α e.symm)
    exact le_trans (by linarith only [s.ratio j p,s.large (j+1) p] : α (j+1) ≤ α j)
      (ih (by omega) (by omega))

theorem Inputs.real_domain (s : Inputs D N d C α E) : Local (charged D d C α) N := by
  have a := s.return_control
  refine ⟨s.nonneg,a.nn,s.start,fun i h => (a.window i h).1,
    fun i h => ⟨(s.peak i h).1,?_⟩,s.t,s.z,?_⟩
  · unfold charged delayCost
    dsimp
    positivity
  intro i v
  apply a.fixed_window v (exp_pos _).le
  intro j x y
  exact (s.swept j (by omega) (by omega)).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (s.slower y v) (by nlinarith [sq_nonneg C])))

theorem Inputs.margins (s : Inputs D N d C α E) : Margins (charged D d C α) N C α :=
  ⟨(one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans s.c,s.large,s.ratio,s.window,s.high,
    fun i v => (s.peak i v).2,fun i v => window_cost s.c (s.large (i+1) v)⟩

theorem Inputs.conclusion (s : Inputs D N d C α E) :
    |log ‖D.original‖ - log ‖D.Z N‖| ≤ 2 * exp (-2*C*α N) :=
  log_margin (D:=charged D d C α) s.real_domain s.margins s.initial s.terminal_price s.terminal_ne

/-- The cancellation of volume growth against the inverse temperature is exact:
β = N/x, v ≤ V N³. This is the scalar content of (6)-(7) in the comparison. -/
theorem phase_budget {k n x v V B ρ : ℝ} (hn : 0 < n) (hx : 0 < x)
    (vmax : v ≤ V * n^3) (b : 0 ≤ B) (small : B * V * k^2 * x^3 ≤ ρ/2) :
    B * (k/(n/x))^2 * v ≤ ρ * (n/x) / 2 := by
  calc
    _ ≤ B * (k/(n/x))^2 * (V*n^3) :=
      mul_le_mul_of_nonneg_left vmax (by positivity)
    _ = B * V * k^2 * x^3 * (n/x) := by field_simp
    _ ≤ ρ / 2 * (n/x) := mul_le_mul_of_nonneg_right small (by positivity)
    _ = _ := by ring

#print axioms Inputs.slower
#print axioms Inputs.real_domain
#print axioms Inputs.margins
#print axioms Inputs.conclusion
#print axioms phase_budget

end YMCS.Marked.FiniteLevel.Depth
