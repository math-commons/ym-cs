import PeakChordGap
import GaugeLinear
/-!
# Recovering the change of the full oriented face from its two paths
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

lemma gap_factor (U : Field M) (x : Site M) (i j : Axis) :
    gap U x i j = chord (Torus.face U x i j) * (side U x j i).val := by
  have z : Torus.face U x i j * side U x j i = side U x i j := by
    unfold Torus.face side
    group
  rw [chord,sub_mul,one_mul]
  change gap U x i j = (Torus.face U x i j * side U x j i).val - _
  rw [z]
  rfl

theorem face_speed (U W : Field M) (x : Site M) (i j : Axis) :
    op.d (Torus.face W x i j) (Torus.face U x i j) ≤
      ‖gap W x i j-gap U x i j‖ + op.d (Torus.face U x i j) 1 *
        op.d (side W x j i) (side U x j i) := by
  let A := chord (Torus.face W x i j)
  let B := chord (Torus.face U x i j)
  let g := side W x j i
  let f := side U x j i
  have e : (A-B)*g.val = gap W x i j-gap U x i j - B*(g.val-f.val) := by
    rw [gap_factor,gap_factor,sub_mul,mul_sub]
    unfold A B g f
    abel
  rw [← chord_diff,← GaugeCover.remove_right _ g,e]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))

lemma Chart.bridge_speed (p : Chart U r) (q₀ : Chart W r)
    (sm : r ≤ 1/4) (u₀ : Interval s t) (e : Site M × Axis) :
    op.d (bridge U W t e) (bridge U W s e) ≤ 8*(t-s)*r :=
  (show Ends r (U e) (W e) from ⟨p.links e,q₀.links e⟩).speed sm u₀

lemma Chart.bridge_travel (p : Chart U r) (q₀ : Chart W r)
    (sm : r ≤ 1/4) (u₀ : Interval s t) (x : Site M) (i j : Axis) :
    op.d (side (bridge U W t) x i j) (side (bridge U W s) x i j) ≤ 16*(t-s)*r :=
  (Forest.mul_dist _ _ _ _).trans ((add_le_add
    (p.bridge_speed q₀ sm u₀ (x,i)) (p.bridge_speed q₀ sm u₀ (Torus.step x i,j))).trans_eq
    (by ring))

#print axioms gap_factor
#print axioms face_speed
#print axioms Chart.bridge_travel

end YMCS.Peak.Lattice
