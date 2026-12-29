import LoopTimePencil
/-!
# Two-sided control of the first difference by the endpoints of the admissible interval
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

lemma convex_slope (f : ℕ → ℂ) (n : ℕ)
    (h : ∀ k : ℕ, k+2 ≤ n → 2 • f (k+1) ≤ f k + f (k+2)) :
    n • (f 1 - f 0) ≤ f n - f 0 := by
  have step (k : ℕ) (u : k+1 ≤ n) : f 1 - f 0 ≤ f (k+1) - f k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      rw [← sub_nonneg]
      refine (sub_nonneg.mpr (h k u)).trans_eq ?_
      rw [two_smul]
      abel
  have run (k : ℕ) (u : k ≤ n) : k • (f 1 - f 0) ≤ f k - f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      exact (add_le_add (ih (by omega)) (step k u)).trans_eq (by abel)
  exact run n le_rfl

lemma segment_slope (f : ℤ → ℂ) {R h : ℤ}
    (p : ∀ t d : ℤ, |t| ≤ R → |t+d+d| ≤ R → 2 • f (t+d) ≤ f t + f (t+d+d))
    {n : ℕ} (u : (n:ℤ) * |h| ≤ R) :
    n • (f h - f 0) ≤ f (n*h) - f 0 := by
  let g := fun k : ℕ => f (k*h)
  have a (k : ℕ) (v : k ≤ n) : |(k:ℤ)*h| ≤ R := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℤ))]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast v : (k:ℤ) ≤ n) (abs_nonneg h)).trans u
  have s (k : ℕ) (v : k+2 ≤ n) : 2 • g (k+1) ≤ g k + g (k+2) := by
    have z := a (k+2) v
    have e : ((↑(k+2:ℕ)):ℤ) * h = k*h+h+h := by push_cast; ring
    have d : ((↑(k+1:ℕ)):ℤ) * h = k*h+h := by push_cast; ring
    rw [e] at z
    unfold g
    rw [e,d]
    exact p _ _ (a k (by omega)) z
  simpa only [g,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul] using convex_slope g n s

lemma two_sided (f : ℤ → ℂ) {R h : ℤ}
    (p : ∀ t d : ℤ, |t| ≤ R → |t+d+d| ≤ R → 2 • f (t+d) ≤ f t + f (t+d+d))
    (b : 0 ≤ f 0) {n : ℕ} (a : 1 ≤ n) (u : (n:ℤ) * |h| ≤ R) :
    0 ≤ f (n*h) - n • (f h - f 0) ∧ 0 ≤ f (-(n*h)) + n • (f h - f 0) := by
  have y : |h| ≤ R := (le_mul_of_one_le_left (abs_nonneg h)
    (show 1 ≤ (n:ℤ) by exact_mod_cast a)).trans u
  have z := p (-h) h (by simpa only [abs_neg] using y) (by simpa only [neg_add_cancel,zero_add] using y)
  rw [neg_add_cancel,zero_add,two_smul] at z
  have d : -(f h - f 0) ≤ f (-h) - f 0 := by
    rw [← sub_nonneg]
    exact (sub_nonneg.mpr z).trans_eq (by abel)
  have w := segment_slope f (h:=-h) p (n:=n) (by rw [abs_neg]; exact u)
  rw [mul_neg] at w
  refine ⟨sub_nonneg.mpr ((segment_slope f p u).trans (sub_le_self _ b)),?_⟩
  have k := (nsmul_le_nsmul_right d n).trans (w.trans (sub_le_self _ b))
  rw [smul_neg] at k
  exact neg_le_iff_add_nonneg.mp k

#print axioms convex_slope
#print axioms segment_slope
#print axioms two_sided

end YMCS.Torus.WilsonLoop.Time
