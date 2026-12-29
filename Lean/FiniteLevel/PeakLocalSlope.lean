import PeakLocalLower
/-!
# A clipped ramp and its exact transition interval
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

def ramp (R z : ℝ) := max 0 (min 1 ((2*R-z)/R))

lemma ramp_one (hr : 0 < R) (a : s ≤ R) : ramp R s = 1 := by
  have e : 1 ≤ (2*R-s)/R := (le_div_iff₀ hr).mpr (by linarith)
  rw [ramp,min_eq_left e,max_eq_right zero_le_one]

lemma ramp_zero (hr : 0 < R) (a : 2*R ≤ s) : ramp R s = 0 := by
  have e := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) hr.le
  rw [ramp,max_eq_left ((min_le_right _ _).trans e)]

lemma ramp_small (R s : ℝ) : |ramp R s| ≤ 1 := by
  rw [ramp,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma ramp_lip (hr : 0 < R) (e : |s-t| ≤ h) :
    |ramp R s - ramp R t| ≤ h/R := by
  have p := (abs_le.mp e).1
  have q₀ := (abs_le.mp e).2
  have u : 0 ≤ h/R := div_nonneg ((abs_nonneg _).trans e) hr.le
  have a (s t : ℝ) (f : t-s ≤ h) : ramp R s ≤ ramp R t + h/R := by
    unfold ramp
    refine max_le (add_nonneg (le_max_left _ _) u) ?_
    refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
    rw [← min_add_add_right]
    refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_right u)) ?_
    rw [← add_div]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) hr.le)
  exact abs_le.mpr ⟨by linarith only [a t s q₀],by linarith only [a s t (by linarith)]⟩

theorem ramp_change (hr : 0 < R) (e : |s-t| ≤ h) (a : ramp R s - ramp R t ≠ 0) :
    R-h < t ∧ t < 2*R+h := by
  obtain ⟨u,v⟩ := abs_le.mp e
  constructor
  · by_contra! b
    have z := (abs_nonneg _).trans e
    exact a (sub_eq_zero.mpr ((ramp_one hr (by linarith)).trans (ramp_one hr (by linarith)).symm))
  by_contra! b
  have z := (abs_nonneg _).trans e
  exact a (sub_eq_zero.mpr ((ramp_zero hr (by linarith)).trans (ramp_zero hr (by linarith)).symm))

#print axioms ramp_lip
#print axioms ramp_change

end YMCS.Peak.Lattice
