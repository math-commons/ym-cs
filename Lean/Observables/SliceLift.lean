import ConditionalForm

/-!
# The integrated two-boundary estimate with an arbitrary finite trial band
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

/-- The real part is sufficient, including for complex amplitudes. -/
lemma cauchy_sq (u v : H) :
    (Complex.re ⟪u,v⟫_ℂ)^2 ≤ ‖u‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) _

/-- G is the conditional score, Y is the mean of the two outside tests,
and z represents the middle-slice function. The outside correlations
need only an upper bound. -/
structure Slice (z G Y : H) (d δ : ℝ) : Prop where
  outside : 2 * ‖Y‖^2 ≤ d + ‖z‖^2
  middle : (⟪z,Y⟫_ℂ).re = ‖z‖^2
  score : (⟪z,G⟫_ℂ).re = ‖z‖^2
  cancel : (⟪G,Y⟫_ℂ).re = 0
  compare : δ * ‖G‖^2 ≤ ‖z‖^2

variable {z G Y : H}

lemma Slice.noise (s : Slice z G Y d δ) :
    δ * ‖z - G‖^2 ≤ (1-δ) * ‖z‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ)]
  simp only [RCLike.re_to_complex,s.score]
  linarith only [s.compare]

lemma Slice.spread (s : Slice z G Y d δ) :
    2 * ‖z - Y‖^2 ≤ d - ‖z‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ)]
  simp only [RCLike.re_to_complex,s.middle]
  linarith only [s.outside]

lemma Slice.pairing (s : Slice z G Y d δ) :
    (‖z‖^2)^2 ≤ ‖z-G‖^2 * ‖z-Y‖^2 := by
  have h : (⟪G,z⟫_ℂ).re = ‖z‖^2 := by
    rw [← inner_conj_symm,Complex.conj_re,s.score]
  have b := cauchy_sq (z-G) (z-Y)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,s.middle,h,s.cancel,inner_self_eq_norm_sq_to_K] at b
  simpa [← Complex.ofReal_pow] using b

theorem Slice.contract (s : Slice z G Y d δ) (p : 0 < δ) (u : δ ≤ 1) :
    (1+δ)*‖z‖^2 ≤ (1-δ)*d := by
  have h : 0 ≤ d-‖z‖^2 := le_trans (by positivity) s.spread
  rcases eq_or_ne z 0 with e|e
  · rw [e,norm_zero] at h ⊢
    have hd : 0 ≤ d := by linarith
    simpa using mul_nonneg (sub_nonneg.mpr u) hd
  have a := mul_le_mul_of_nonneg_left s.pairing (show 0 ≤ 2*δ by positivity)
  have b := mul_le_mul_of_nonneg_right s.noise (sq_nonneg ‖z-Y‖)
  have c := mul_le_mul_of_nonneg_left s.spread
    (mul_nonneg (sub_nonneg.mpr u) (sq_nonneg ‖z‖))
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr e) 2)
  linarith only [a,b,c]

/-- A lift is needed only for the image of the slab outside the
trial coordinates. The trial map need not commute with the slab. -/
def HasLift (S : E →L[ℂ] E) (R : E →ₗ[ℂ] B) (J : E → H) (δ : ℝ) :=
  ∀ f, R (S f) = 0 → ‖J (S f)‖ = ‖S f‖ ∧ ∃ G Y, Slice (J (S f)) G Y (‖f‖^2) δ

theorem HasLift.norm (s : HasLift S R J δ) (p : 0 < δ) (u : δ ≤ 1)
    (f : E) (e : R (S f) = 0) : (1+δ)*‖S f‖^2 ≤ (1-δ)*‖f‖^2 := by
  obtain ⟨a,G,Y,h⟩ := s f e
  rw [← a]
  exact h.contract p u

#print axioms cauchy_sq
#print axioms Slice.noise
#print axioms Slice.spread
#print axioms Slice.pairing
#print axioms Slice.contract
#print axioms HasLift.norm

end YMCS.Five.Exterior.Slab.Integrated
