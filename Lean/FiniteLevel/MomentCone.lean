import MomentGate
/-!
# An exact test for all nonnegative quadratics on the Wilson trace interval
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
open ThinDisk
variable {n m j l r : ℕ}

def feasible (a b c : ℝ) : Prop := 0 ≤ c ∧ c ≤ a ∧ b^2 ≤ a*c

def valid (x y z : ℝ) : Prop := ∀ t : ℝ, |t| ≤ 1 → 0 ≤ x + y*t + z*t^2

variable {a b c x y z : ℝ}

lemma feasible.affine (h : feasible a b c) : |b| ≤ a := by
  have ha := h.1.trans h.2.1
  have e : b^2 ≤ a^2 := h.2.2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h.2.1 ha)
  exact le_of_sq_le_sq (by rwa [sq_abs]) ha

lemma feasible.nonneg (h : feasible a b c) (v : valid x y z) : 0 ≤ x*a + y*b + z*c := by
  have ha := h.1.trans h.2.1
  rcases ha.eq_or_lt with e | p
  · have f := le_antisymm (h.2.1.trans e.ge) h.1
    have g := abs_nonpos_iff.mp (h.affine.trans e.ge)
    rw [← e,f,g]
    simp
  let t := √(c/a)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have s : a*t^2 = c := by
    rw [show t^2 = c/a from Real.sq_sqrt (div_nonneg h.1 ha),mul_div_cancel₀ _ p.ne']
  have u : t ≤ 1 := by
    have q : t^2 ≤ 1 := (mul_le_mul_iff_right₀ p).mp (by rw [s,mul_one]; exact h.2.1)
    nlinarith
  have w : |b| ≤ a*t := by
    apply le_of_sq_le_sq _ (mul_nonneg ha ht)
    rw [sq_abs,mul_pow,pow_two a,mul_assoc,s]
    exact h.2.2
  have i := mul_nonneg ha (v t (by rwa [abs_of_nonneg ht]))
  have j := mul_nonneg ha (v (-t) (by rwa [abs_neg,abs_of_nonneg ht]))
  rcases le_total 0 y with k | k
  · linarith only [i,j,congrArg (fun d => z*d) s,
      mul_le_mul_of_nonneg_left (abs_le.mp w).1 k]
  · linarith only [i,j,congrArg (fun d => z*d) s,
      mul_le_mul_of_nonpos_left (abs_le.mp w).2 k]

theorem feasible_iff : feasible a b c ↔
    ∀ x y z, valid x y z → 0 ≤ x*a + y*b + z*c := by
  refine ⟨fun h _ _ _ => h.nonneg,fun g => ⟨?_,?_,?_⟩⟩
  · simpa using g 0 0 1 (by intro t _; simpa using sq_nonneg t)
  · have q := g 1 0 (-1) (by
      intro t h
      have u := abs_le.mp h
      nlinarith [u.1,u.2])
    linarith
  · apply Wall.quadratic
    intro t
    have q := g (t*t) (2*t) 1 (by intro u _; nlinarith [sq_nonneg (t+u)])
    linarith only [q]

#print axioms feasible.affine
#print axioms feasible.nonneg
#print axioms feasible_iff

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
