import EvenBareAbsolute
/-!
# One relative bound for the partition function and every retained variation
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

open LocalDet Vacuum.Forest
namespace Positive
variable {β t r D : ℝ} {k : ℤ} {a : ℝ → ℝ}


variable {y : ℝ} {S : Set (Field N)}

theorem capture (s : MeasurableSet S) (z : 0 ≤ y)
    (w : mass β k Sᶜ ≤ exp (-y)/2 * mass β k (Set.univ : Set (Field N))) :
    mass β k (Set.univ : Set (Field N)) ≤ 2*mass β k S ∧
    mass β k Sᶜ ≤ exp (-y)*mass β k S ∧
    ‖Z N β k - cut β k S‖ ≤ exp (-y)*mass β k S := by
  have f : 0 ≤ mass β k (Set.univ : Set (Field N)) := integral_nonneg fun _ => norm_nonneg _
  have g : exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : mass β k (Set.univ : Set (Field N)) ≤ 2*mass β k S := by
    linarith only [split (β:=β) (k:=k) s,w,mul_le_mul_of_nonneg_right g f]
  have u : mass β k Sᶜ ≤ exp (-y)*mass β k S := by
    linarith only [w,mul_le_mul_of_nonneg_left h (exp_pos (-y)).le]
  exact ⟨h,u,(deleted s).trans u⟩

def Captured (β : ℝ) (k : ℤ) (y : ℝ) (S : Set (Field N)) :=
  mass β k (Set.univ : Set (Field N)) ≤ 2*mass β k S ∧
    mass β k Sᶜ ≤ exp (-y)*mass β k S ∧
    ‖Z N β k - cut β k S‖ ≤ exp (-y)*mass β k S

theorem retained (l : EvenBox N) (p : Prices 1 D) (hr : 0 < r) (b : 1 ≤ β)
    {q : ℕ} (u : overhead q+Mirror.bill q D β ≤ β*r/4)
    (c : 2*(Fintype.card (Place N):ℝ) ≤ exp (β*r/4))
    (s : MeasurableSet S) (h : small N r ⊆ S) (z : 0 ≤ y) (a' : y ≤ β*r/4) :
    Captured β (↑(2*q:ℕ)) y S := by
  have e : 0 ≤ β*r := mul_nonneg (zero_le_one.trans b) hr.le
  apply capture s z
  refine (arbitrary l p hr b (t:=β*r/2) (by linarith only [e]) (by linarith only [u]) h).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [mul_right_comm,mul_comm _ (2:ℝ)]
  refine (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans ?_
  rw [← exp_add,Real.exp_le_exp]
  linarith only [a']

end Positive

#print axioms Positive.capture
#print axioms Positive.retained

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
