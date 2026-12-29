import PeakLocalMargin
/-!
# Bounded local force gives both equations on the cutoff support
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

def InBall (χ ρ : Site M → ℝ) (R : ℝ) := ∀ x, χ x ≠ 0 → ρ x ≤ R

def Force (U : Field M) (h : ℝ) (W : Axis → Uniform M) (ρ : Site M → ℝ) (R b : ℝ) :=
  ∀ i j x, ρ x ≤ R → ‖curl h (backwards (direct U)) W i j x‖ ≤ b

def price (h t q l b : ℝ) := 84*t + 10*h + 2*(392*q+28*l)*t + b

theorem Width.equations (w : Width U h t n) (hh : 0 < h) (ht : 0 < t)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (hb : 0 ≤ b) (f : Radial ρ h)
    (res : ∀ i j, ‖curlResidue U h n W i j‖ ≤ 4*h+2*(392*q+28*l)*t)
    (force : Force U h W ρ (R+16*t) b) (cutoff : InBall χ ρ R) :
    LocalEqs U h (trial U h n) χ (price h t q l b) := by
  intro x hx
  constructor
  · refine (norm_le_pi_norm _ _).trans (w.bianchi.trans ?_)
    unfold price
    linarith only [hh,hb,show 0 ≤ 2*(392*q+28*l)*t by positivity]
  intro i j
  let g := pairShift U n i j (curl h (backwards (direct U)) W i j)
  have a : ‖g x‖ ≤ b := w.force hh f hb (force i j) (cutoff x hx) i j
  have d : ‖curl h (direct U) (trial U h n) i j x + g x‖ ≤ 4*h+2*(392*q+28*l)*t :=
    (norm_le_pi_norm (curlResidue U h n W i j) x).trans (res i j)
  have e := (norm_sub_le _ _).trans (add_le_add d a)
  rw [add_sub_cancel_right] at e
  refine e.trans ?_
  unfold price
  linarith only [hh,ht]

#print axioms Width.equations

end YMCS.Peak.Lattice
