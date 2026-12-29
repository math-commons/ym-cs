import PeakLocalVolume
/-!
# Mesh-independent derivative cost of a persistent peak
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

theorem Radial.lower (f : Radial ρ h) (base : ρ x = 0) (U : Field M)
    (hh : 0 < h) (low : 6*h ≤ s) (high : s ≤ R) (wide : Wide M h R)
    (cutoff : ∀ x, |χ x| ≤ 1) (save : ∀ x, ρ x ≤ s → χ x = 1)
    (peak : PeakOn (zone ρ s) (F i)) (thin : 16*(h^3 * mass ρ (s+R) (F i)) ≤ (R/6)^3) :
    (s/6)^3 ≤ 16*R^2*(h^3 * full h (transport U) (band χ F)) := by
  obtain ⟨T,ne,large,d⟩ := many hh (low.trans high) wide
  have thin' : 16 * mass ρ (s+R) (F i) ≤ T.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < h^3)
    rw [mul_left_comm]
    exact thin.trans large
  have small : Wide M h s := fun i => high.trans (wide i)
  have a : ∀ y ∈ zone ρ s, ρ y ≤ s := fun _ hy => (mem_filter.mp hy).2
  have b := poincare U f hh cutoff (fun y hy => save y (a y hy)) a peak ne d thin'
  refine (f.volume base hh low small).trans ?_
  rw [mul_left_comm (16*R^2)]
  exact mul_le_mul_of_nonneg_left b (by positivity)

theorem Radial.necessary (f : Radial ρ h) (base : ρ x = 0) (u : Cap U h)
    (hh : 0 < h) (low : 6*h ≤ s) (high : s ≤ R) (wide : Wide M h R)
    (cutoff : ∀ x, |χ x| ≤ 1) (save : ∀ x, ρ x ≤ s → χ x = 1)
    (peak : PeakOn (zone ρ s) (F i)) (thin : 16*(h^3 * mass ρ (s+R) (F i)) ≤ (R/6)^3)
    (hm : 0 ≤ m) (size : ∀ i, ‖F i‖ ≤ 1) (e : LocalEqs U h F χ p)
    (test : -δ ≤ m * exterior h (transport U) (band χ F) + sineTerm U h (band χ F)) :
    (s/6)^3 ≤ 16*R^2*(h^3 * upper m p h (weight χ) (loss χ h F) δ) := by
  refine (f.lower base U hh low high wide cutoff save peak thin).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (e.upper_bound u hh hm size test) (by positivity)) (by positivity)

#print axioms Radial.lower
#print axioms Radial.necessary

end YMCS.Peak.Lattice
