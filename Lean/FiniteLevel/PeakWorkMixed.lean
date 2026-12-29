import PeakWorkTranslate
/-!
# Transfer the vacuum kernel to the bracket at a first-moment cost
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

theorem Matched.oneMass (p : Matched P paths K) (hh : 0 < h) (hb : 0 ≤ b)
    (e : ∀ i j, oneMass h (delta i (F j)) ≤ b) (j : Axis) :
    oneMass h ((P F-F) j) ≤ K*b := by
  rw [p.reads,Pi.sub_apply,liftKernel,add_sub_cancel_left]
  exact (oneMass_correction hh e _).trans (mul_le_mul_of_nonneg_right
    ((moment_le _).trans (p.price j)) hb)

theorem SymmetricForm.transfer (f : SymmetricForm P h) (p : Matched P paths K)
    (hh : 0 < h) (hb : 0 ≤ b) (size : ∀ i, ‖F i‖ ≤ 1)
    (e : ∀ i j, oneMass h (delta i (H j)) ≤ b) :
    |form P h F H - pairing h F H| ≤ 3*(K*b) := by
  have eq : form P h F H - pairing h F H = pairing h F (P H-H) := by
    rw [f F H,form,pairing_comm h (P H)]
    simp only [pairing,Pi.sub_apply,pair_sub_right,sum_sub_distrib]
  rw [eq]
  exact (pairing_bound hh zero_le_one size (p.oneMass hh hb e)).trans_eq (by ring)

theorem SymmetricForm.mixed (f : SymmetricForm P h) (p : Matched P paths K)
    (s₀ : LocalProbe V o h R) (v₀ : SmoothProbe U h L V) (cap : Cap U h)
    (link : LinkCap U h b) (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R)
    (hl : 0 ≤ L) (hb : 0 ≤ b) :
    2*form P h (dual U h) (squareFace V) ≤ h^3*sineTerm U h V + 6*K*variationCost R L b*h := by
  have a := volumeCost_pos hr
  have z : 0 ≤ variationCost R L b * h := by unfold variationCost; positivity
  have e := (abs_le.mp (f.transfer p hh z (cap.dual_le hh)
    (s₀.forward v₀ link hh sm hr hl hb))).2
  rw [← mixed_energy hh]
  linarith only [e]

#print axioms SymmetricForm.transfer
#print axioms SymmetricForm.mixed

end YMCS.Peak.Lattice
