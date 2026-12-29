import PeakLocalTargets
/-!
# A local covariant Poincaré lower bound from a positive-density peak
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

def PeakOn (A : Finset (Site M)) (v : Uniform M) := ∀ x ∈ A, 1/2 ≤ ‖v x‖

lemma PeakOn.saved (a : PeakOn A v₀) (cutoff : ∀ x ∈ A, χ x = 1) :
    (A.card:ℝ)/4 ≤ pile A (cut χ v₀) 0 := by
  have y : (A.card:ℝ)/4 = ∑ _x ∈ A, (1/2:ℝ)^2 := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [y,pile]
  refine sum_le_sum fun x hx => ?_
  rw [add_zero,cut_at,cutoff x hx,one_smul]
  exact pow_le_pow_left₀ (by norm_num) (a x hx) _

theorem poincare (U : Field M) (f : Radial ρ h) (hh : 0 < h)
    (cutoff : ∀ x, |χ x| ≤ 1) (save : ∀ x ∈ A, χ x = 1)
    (a : ∀ x ∈ A, ρ x ≤ s) (peak : PeakOn A (F i))
    (nonempty : T.Nonempty) (d : ∀ y ∈ T, Reach h R y)
    (thin : 16*mass ρ (s+R) (F i) ≤ T.card) :
    (A.card:ℝ) ≤ 16*R^2 * full h (transport U) (band χ F) := by
  have low (y : Site M) (hy : y ∈ T) := (peak.saved save).trans
    ((d y hy).pile_le hh U (band χ F) i A)
  have c := sum_le_sum low
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at c
  have b := pile_sum f cutoff (F i) d a
  have tp : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr nonempty
  apply le_of_mul_le_mul_left _ tp
  change ∑ y ∈ T, pile A (band χ F i) y ≤ _ at b
  linarith only [b,c,mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg (α:=ℝ) A.card)]

#print axioms poincare

end YMCS.Peak.Lattice
