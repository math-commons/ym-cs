import PeakTestCompression
/-!
# Vacuum compression on all exact fields with the stationary coercivity constant
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

lemma bounded_rescale (E : Axis → Uniform M) : ∃ t : ℝ, 0 < t ∧ Bounded (t • E) := by
  have p : 0 < 1+‖E‖ := by positivity
  refine ⟨(1+‖E‖)⁻¹,inv_pos.mpr p,?_⟩
  intro i x
  rw [Pi.smul_apply,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    inv_mul_le_iff₀ p,mul_one]
  exact ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans (le_add_of_nonneg_left zero_le_one)

theorem CurrentEstimate.positive (z : CurrentEstimate paths A₀ R J)
    (hr : 0 < R) (f : ChartFloor A₀ t c) (ht : 0 < t) (hc : 0 ≤ c) (hk : 0 ≤ K)
    (a : Matched P paths K) (sym : SymmetricForm P 1) : PositiveExact P 1 c := by
  intro F e
  obtain ⟨E,rfl⟩ := e.potential
  obtain ⟨s,hs,p⟩ := bounded_rescale E
  have u₀ := z.bounded_compression hr f ht hc hk a sym p
  rw [curl_scale,pairing_square,form_smul,form_smul_left] at u₀
  have u₁ : c * pairing 1 (rawCurl 1 E) (rawCurl 1 E) ≤ form P 1 (rawCurl 1 E) (rawCurl 1 E) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    linarith only [u₀]
  rw [form,pairing_comm 1 (P _)] at u₁
  simpa only [pairing,pair_norm_sq] using u₁

#print axioms CurrentEstimate.positive

end YMCS.Peak.Lattice
