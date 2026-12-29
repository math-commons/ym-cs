import StripTrial
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}
variable (T : ThermalGrid n)

/-- Two unnormalized alternating arrays obtained by turning the same
insertions through successive axes. The two log traces are m*x and
2*y. -/
structure Collapse (m x y : ℝ) where
  I : Type
  values : I → ℝ
  many : NormAt values m x
  two : NormAt values 2 y

theorem Collapse.shrink (r : Collapse s x y) (h : 2 ≤ s) : x ≤ y :=
  r.many.le (by linarith) (r.two.unit.raise (by norm_num) h)

/-- A is the log Hilbert–Schmidt norm in the last direction. Hence
2*A is the log of the unnormalized sewn trace on a × b × 2. C has
the same convention on the final cube. -/
structure Last (s a b p q : ℝ) where
  side : T.allowed s
  left : T.allowed a
  right : T.allowed b
  J : Type
  z : J → ℝ
  trace : StripTrace (T.logs a b) z s (p+s*(a*b*T.pressure s a b))
  A : ℝ
  B : ℝ
  C : ℝ
  hs : NormAt z 2 A
  cutB : Collapse b (2*A/b) B
  cutA : Collapse a (2*B/a) C
  dominates : exp (2*C-8*T.pressure 2 2 2) ≤ q

variable {T} (L : Last T s a b p q)
theorem Last.reduce (hs : 2 ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    p / b / a ≤ (2*L.C-8*T.pressure 2 2 2)/8 + (g s*n - n/8) := by
  have e := L.trace.normalized hs (T.spectrum _ _ _ L.side L.left L.right)
    (L.hs.unit.raise (by norm_num) hs)
  have m : 0 < a := by linarith
  have k : 0 < b := by linarith
  have i : p ≤ L.A - a*b*T.pressure s a b := by linarith only [e]
  have j := div_le_div_of_nonneg_right (L.cutB.shrink hb) m.le
  rw [mul_div_assoc,mul_div_assoc] at j
  have z := L.cutA.shrink ha
  rw [mul_div_assoc] at z
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right i k.le) m.le).trans ?_
  rw [sub_div,sub_div,show a*b*T.pressure s a b / b / a = T.pressure s a b by field_simp]
  linarith only [j,z,T.finish hs ha hb L.side L.left L.right]

end
end YMCS.StripPrice
