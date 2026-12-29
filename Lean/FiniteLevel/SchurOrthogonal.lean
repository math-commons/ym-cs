import SchurPredict
/-!
# Stationarity from a global minimum along additive displacements
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {q : X → X → ℝ} {p σ : Y → Y → ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P L : X →+ Y} {T : Y →+ X} {W : H →+ X} {S : AddSubgroup X}

lemma additive_lower {f : Y → ℝ} {C : ℝ}
    (a : ∀ y z, f (y+z) = f y + f z) (b : ∀ y, C ≤ f y) (y : Y) : 0 ≤ f y := by
  by_contra! n
  obtain ⟨m,r⟩ := exists_nat_gt ((-C)/(-f y))
  have e (j : ℕ) : f (j • y) = (j:ℝ)*f y := by
    induction j with
    | zero =>
      have u := a 0 0
      rw [zero_add] at u
      simp only [zero_smul, Nat.cast_zero, zero_mul]
      linarith
    | succ j ih =>
      rw [succ_nsmul, a, ih, Nat.cast_succ]
      ring
  have z := b (m • y)
  rw [e] at z
  linarith only [z, (div_lt_iff₀ (neg_pos.mpr n)).mp r]

lemma additive_zero {f : Y → ℝ} {C : ℝ}
    (a : ∀ y z, f (y+z) = f y + f z) (b : ∀ y, C ≤ f y) (y : Y) : f y = 0 := by
  have e := a 0 0
  have h := a y (-y)
  rw [add_neg_cancel] at h
  rw [zero_add] at e
  linarith only [e,h,additive_lower a b y,additive_lower a b (-y)]

omit [InnerProductSpace ℝ H] in
theorem stationary_of_min (a : Energy q) (d : Energy σ)
    (m : ∀ y, q (T y) (T y) + σ (y-P (T y)) (y-P (T y)) = p y y)
    (l : ∀ y h, p y y ≤ q (T y+W h) (T y+W h) +
      σ (y-P (T y+W h)) (y-P (T y+W h))) (y : Y) (h : H) :
    q (T y) (W h) = σ (y-P (T y)) (P (W h)) := by
  let f (z : Y) := q (T z) (W h) - σ (z-P (T z)) (P (W h))
  have e : ∀ u v, f (u+v) = f u + f v := by
    intro u v
    simp only [f, map_add, a.add]
    rw [show u+v-(P (T u)+P (T v)) = (u-P (T u))+(v-P (T v)) by abel,d.add]
    ring
  have b : ∀ z, -(q (W h) (W h) + σ (P (W h)) (P (W h)))/2 ≤ f z := by
    intro z
    have t := l z h
    rw [a.expand,map_add,sub_add_eq_sub_sub,d.minus] at t
    unfold f
    linarith only [m z,t]
  exact sub_eq_zero.mp (additive_zero e b y)

#print axioms additive_lower
#print axioms additive_zero
#print axioms stationary_of_min

end YMCS.Curvature.Block
