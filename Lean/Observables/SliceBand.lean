import SliceLift

/-!
# A finite-rank physical transfer estimate from an integrated comparison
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

lemma tanh_rate (x : ℝ) :
    tanh x = (1-exp (-x)^2)/(1+exp (-x)^2) := by
  rw [Real.tanh_eq,exp_neg]
  have p := exp_pos x
  field_simp

lemma rate_iff : tanh (M*t) ≤ δ ↔ 1-δ ≤ (1+δ)*exp (-M*t)^2 := by
  rw [tanh_rate,div_le_iff₀ (by positivity),neg_mul]
  constructor <;> intro h <;> linarith only [h]

lemma restrict_of_sq (k : 0 ≤ q)
    (s : ∀ f, R (S f) = 0 → ‖S f‖^2 ≤ q^2 * ‖f‖^2) :
    Restricted S (R.comp S.toLinearMap) q := by
  intro f e
  have a := s f e
  rw [← mul_pow] at a
  have h := le_of_sq_le_sq a (by positivity)
  exact ((Complex.re_le_norm _).trans (norm_inner_le_norm f (S f))).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg f)).trans_eq (by ring))

theorem HasLift.restricted (s : HasLift S R J δ) (p : 0 < δ) (u : δ ≤ 1)
    (k : 0 ≤ q) (h : 1-δ ≤ (1+δ)*q^2) :
    Restricted S (R.comp S.toLinearMap) q := by
  refine restrict_of_sq k fun f e => ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+δ)
  exact (s.norm p u f e).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq
    (mul_assoc _ _ _))

variable [FiniteDimensional ℂ B]
variable {v : Fin (r+1) → E} {l : Fin (r+1) → ℝ} {X : ℕ → ℝ} {g : ℝ → ℝ}

/-- S is normalized by its top eigenvalue, with the heat-list
normalization applied at this slab time. -/
theorem HasLift.exclusion (s : HasLift S R J δ) (p : 0 < δ) (u : δ ≤ 1)
    (k : Module.finrank ℂ B ≤ r) (w : Orthonormal ℂ v)
    (e : ∀ i, S (v i) = (l i:ℂ) • v i) (h : ∀ i, a ≤ l i)
    (b : tanh (M*t) ≤ δ) : a ≤ exp (-M*t) :=
  minmax k (s.restricted p u (exp_pos _).le (rate_iff.mp b)) w e h

theorem HasLift.above (s : HasLift S R J δ) (p : 0 < δ) (u : δ ≤ 1)
    (k : Module.finrank ℂ B ≤ r) (w : Orthonormal ℂ v)
    (e : ∀ i, S (v i) = (thermal X t i.val : ℂ) • v i)
    (h : HeatList g X) (j : 0 < t) (b : tanh (M*t) ≤ δ) : Above X r M :=
  transfer_test h j (s.exclusion p u k w e
    (fun i => (thermal_list h j).order (Nat.le_of_lt_succ i.isLt)) b)

lemma force_ratio (c : ℝ) (p : 0 ≤ c) :
    tanh (M*t) ≤ (1+2*c)⁻¹ ↔ c ≤ (1+c)*exp (-M*t)^2 := by
  rw [rate_iff]
  have h : 0 < 1+2*c := by positivity
  constructor
  · intro k
    have v := (mul_le_mul_iff_right₀ h).mpr k
    rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne',← mul_assoc,mul_add,mul_one,
      mul_inv_cancel₀ h.ne'] at v
    linarith
  intro k
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne',← mul_assoc,mul_add,mul_one,
    mul_inv_cancel₀ h.ne']
  linarith

#print axioms tanh_rate
#print axioms rate_iff
#print axioms restrict_of_sq
#print axioms HasLift.restricted
#print axioms HasLift.exclusion
#print axioms HasLift.above
#print axioms force_ratio

end YMCS.Five.Exterior.Slab.Integrated
