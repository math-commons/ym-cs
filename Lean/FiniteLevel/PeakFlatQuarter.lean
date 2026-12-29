import PeakFlatPack
/-!
# A geometric estimate at fourth-root scale
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

def fourth (s : ℝ) := √(√s)

lemma fourth_nonneg (s : ℝ) : 0 ≤ fourth s := Real.sqrt_nonneg _
lemma fourth_pos (hs : 0 < s) : 0 < fourth s := by unfold fourth; positivity
lemma fourth_mono (e : s ≤ t) : fourth s ≤ fourth t :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt e)
lemma fourth_sq (s : ℝ) : (fourth s)^2 = √s := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma fourth_pow (hs : 0 ≤ s) : (fourth s)^4 = s := by
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,fourth_sq,Real.sq_sqrt hs]

theorem fourth_double (hs : 0 ≤ s) : 9*fourth s ≤ 8*fourth (2*s) := by
  have u := fourth_nonneg s
  have v := fourth_nonneg (2*s)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,fourth_pow hs,fourth_pow (by positivity)]
  linarith

lemma fourth_gap (hs : 0 ≤ s) (hk : 0 ≤ K) :
    K*fourth s + 8*K*fourth s ≤ 8*K*fourth (2*s) := by
  linarith only [mul_le_mul_of_nonneg_left (fourth_double hs) hk]

#print axioms fourth_pow
#print axioms fourth_gap

end YMCS.Peak.Lattice
