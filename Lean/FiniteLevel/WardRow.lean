import WardDifference
/-!
# Telescoping the two translated curvature differences across a row
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {A : Type*} [AddCommGroup A] (v : A) (f : A → ℂ) (s : ℕ) (z : A)

def row (v : A) (s : ℕ) (f : A → ℂ) (z : A) :=
  ∑ r ∈ range s, ∑ t ∈ range s, f (z + r • v - t • v)

lemma span_diff :
    ∑ t ∈ range s, diff (-v) f (z - t • v) = f (z - s • v) - f z := by
  have t := Finset.sum_range_sub (fun p => f (z - p • v)) s
  simpa only [diff, succ_nsmul, sub_add_eq_sub_sub, sub_eq_add_neg, zero_smul,
    add_zero, neg_zero, neg_add, add_assoc] using t

lemma advance :
    ∑ t ∈ range s, diff v f (z + t • v) = f (z + s • v) - f z := by
  have t := Finset.sum_range_sub (fun p => f (z + p • v)) s
  simpa only [diff, succ_nsmul, add_assoc, zero_smul, add_zero] using t

lemma shift (w : A) : diff v f (z - w) = diff v (fun x => f (x-w)) z := by
  simp only [diff, sub_add_eq_add_sub]

theorem row_diff :
    row v s (diff (-v) (diff v f)) z =
      2*f z - f (z+s • v) - f (z-s • v) := by
  simp only [row, span_diff, sum_sub_distrib]
  rw [sum_congr rfl (fun _ _ => shift v f _ (s • v)), advance, advance]
  simp only [add_sub_cancel_right]
  ring

lemma row_add (g : A → ℂ) : row v s (f + g) z = row v s f z + row v s g z := by
  simp only [row, Pi.add_apply, sum_add_distrib]

lemma row_cross (w : A) (m : ℕ) :
    row v s (row w m f) z = row w m (row v s f) z := by
  unfold row
  have e (α β : ℕ → ℕ → A) :
      (∑ i ∈ range s, ∑ j ∈ range s, ∑ k ∈ range m, ∑ l ∈ range m,
        f (z + α i j + β k l)) =
      ∑ k ∈ range m, ∑ l ∈ range m, ∑ i ∈ range s, ∑ j ∈ range s,
        f (z + β k l + α i j) := by
    have b := sum_comm (s:=range s ×ˢ range s) (t:=range m ×ˢ range m)
      (f:=fun x y => f (z + α x.1 x.2 + β y.1 y.2))
    simpa only [sum_product, add_right_comm z] using b
  simpa only [sub_eq_add_neg,add_assoc] using
    e (fun i j => i • v - j • v) (fun i j => i • w - j • w)

#print axioms span_diff
#print axioms advance
#print axioms shift
#print axioms row_diff
#print axioms row_add
#print axioms row_cross

end YMCS.Curvature
