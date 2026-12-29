import WardAxial
/-!
# Opposite axial signs remove a harmonic offset from reflection estimates
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {z : ℂ} {p q D M C B : ℝ} {s h k N : ℕ} {d : ℕ → ℝ}

theorem opposite (a : ‖(p:ℂ) - z‖ ≤ D) (b : ‖-(q:ℂ) - z‖ ≤ D) : p + q ≤ 2*D := by
  have h := (norm_sub_le ((p:ℂ)-z) (-(q:ℂ)-z)).trans (add_le_add a b)
  rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real] at h
  rw [two_mul]
  exact (le_abs_self _).trans h

structure Sample (M C B : ℝ) (k : ℕ) (z : ℂ) (D : ℝ) : Prop where
  witness : ∃ (d : ℕ → ℝ) (s h N : ℕ) (q : ℝ),
    Axial d N B ∧ s+h+k*h ≤ N ∧ 0 ≤ q ∧
    ((‖(d s:ℂ) - z‖ ≤ D ∧ ‖-(q:ℂ) - z‖ ≤ D) ∨
     (‖(q:ℂ) - z‖ ≤ D ∧ ‖-(d s:ℂ) - z‖ ≤ D)) ∧ M ≤ d (s+h) + C

theorem Sample.upper (a : Sample M C B k z D) : M ≤ 4*D + B/2^k + C := by
  obtain ⟨d,s,h,N,q,t,e,r,g,m⟩ := a.witness
  have w := t.interpolate e
  rcases g with ⟨g,f⟩ | ⟨g,f⟩
  · linarith only [opposite g f, m, w, r]
  · linarith only [opposite g f, m, w, r]

theorem product_upper {x y a : ℝ} (n : 0 ≤ x) (m : 0 ≤ y)
    (r : x ≤ a) (s : y ≤ a) (t : M^2 ≤ x*y) : M ≤ a := by
  have w := mul_le_mul r s m (n.trans r)
  nlinarith only [n.trans r, w, t]

theorem boundary_absorb {x y H : ℝ} (n : 0 ≤ x) (m : 0 ≤ y)
    (u : Sample x C B k z D) (v : Sample y C B k z D)
    (t : M^2 ≤ x*y) (r : D ≤ M/8 + H) :
    M ≤ 8*H + 2*(B/2^k + C) := by
  linarith only [product_upper n m u.upper v.upper t, r]

#print axioms opposite
#print axioms Sample.upper
#print axioms product_upper
#print axioms boundary_absorb

end YMCS.Curvature
