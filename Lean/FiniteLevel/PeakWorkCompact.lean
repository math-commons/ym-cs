import PeakWorkOne
/-!
# Summing local remainders in physical units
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

def volumeCost (R : ℝ) := (3*(R+1))^3

lemma volumeCost_pos (hr : 0 ≤ R) : 0 ≤ volumeCost R := by
  unfold volumeCost
  positivity

theorem oneMass_local {w : Uniform M} (hh : 0 < h) (hs : h ≤ 1)
    (hr : 0 ≤ R) (hb : 0 ≤ b) (e : ∀ x, ‖w x‖ ≤ b)
    (s : ∀ x, R+h < radius h o x → w x = 0) :
    oneMass h w ≤ volumeCost R*b := by
  let A := zone (radius h o) (R+h)
  have a : ∑ x, ‖w x‖ = ∑ x ∈ A, ‖w x‖ := by
    refine (sum_subset (subset_univ A) fun x _ hx => ?_).symm
    rw [s x (lt_of_not_ge (fun p => hx (mem_filter.mpr ⟨mem_univ _,p⟩))),norm_zero]
  have d : h^3*A.card ≤ volumeCost R := by
    refine (zone_card o hh (show h ≤ R+h by linarith)).trans ?_
    unfold volumeCost
    gcongr
  rw [oneMass,a]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => e x)
    (by positivity : 0 ≤ h^3)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d hb

theorem LocalProbe.price (s : LocalProbe V o h R) (p : SmoothProbe U h L V)
    (cap : Cap U h) (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R)
    (ha : |a| ≤ 1) (hl : 0 ≤ L) (i : Axis) :
    oneMass h (remnant U h a V i) ≤ volumeCost R*((88+10*L)*h) :=
  oneMass_local hh sm hr (by positivity) (p.expansion cap hh sm ha i)
    (fun _ hit => (s.off U hh hit a i).2.2)

#print axioms oneMass_local
#print axioms LocalProbe.price

end YMCS.Peak.Lattice
