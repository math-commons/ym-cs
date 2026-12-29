import PeakShiftTravel
/-!
# Unit sum matrix-valued kernels with a finite absolute first moment
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
structure Tap (I : Type) where
  weight : ℝ
  path : List (I × Bool)
  input : I

def moment (k : List (Tap I)) :=
  (k.map fun p => |p.weight| * (p.path.length:ℝ)).sum

def correction (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) (k : List (Tap I)) :=
  (k.map fun p => p.weight • (along A p.path (v p.input) - v p.input)).sum

def Spread (A : I → E ≃ₗᵢ[ℝ] E) (v w : I → E) (q : ℝ) :=
  ∀ i, ∃ k, moment k ≤ q ∧ w i - v i = correction A v k

omit [Fintype I] in
theorem Averager.correction (p : Averager h A J b m) (hh : 0 < h)
    (hv : ∀ i, ‖v i‖ ≤ r) (k : List (Tap I)) :
    ‖J (Shift.correction A v k)‖ ≤ moment k * (h*(b+m)*r) := by
  induction k with
  | nil => simp [Shift.correction,moment]
  | cons a k ih =>
    have ha : 0 ≤ b+m := add_nonneg p.cost p.high
    have e := (p.path hh a.path (v a.input)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv _) (by positivity))
        (Nat.cast_nonneg _))
    change ‖J (a.weight • (along A a.path (v a.input) - v a.input) + Shift.correction A v k)‖ ≤
      (|a.weight| * a.path.length + moment k) * _
    rw [map_add,map_smul,map_sub,add_mul,mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

omit [Fintype I] in
theorem Spread.first {w : I → E} (f : Spread A v w q)
    (p : Averager h A J b m) (hh : 0 < h) (hv : ∀ i, ‖v i‖ ≤ r) (i : I) :
    ‖J (w i) - J (v i)‖ ≤ q * (h*(b+m)*r) := by
  obtain ⟨k,price,e⟩ := f i
  rw [← map_sub,e]
  have ha := add_nonneg p.cost p.high
  have hr := (norm_nonneg _).trans (hv i)
  exact (p.correction hh hv k).trans (mul_le_mul_of_nonneg_right price (by positivity))

#print axioms Averager.correction
#print axioms Spread.first

end YMCS.Peak.Shift
