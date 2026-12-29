import StripStretch
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}
variable (T : ThermalGrid n)

/-- Logs of all nonzero singular values, with both even sewings.
Zero target expectations can be handled before forming this record. -/
structure Trial (s a b p : ℝ) where
  side : T.allowed s
  left : T.allowed a
  right : T.allowed b
  q : ℝ
  lower : T.allowed q
  upper : T.allowed (q+2)
  min : 2 ≤ q
  lo : q ≤ s
  hi : s ≤ q+2
  J : Type
  z : J → ℝ
  trace : StripTrace (T.logs a b) z s (p+s*(a*b*T.pressure s a b))
  x : ℝ
  y : ℝ
  first : NormAt z q x
  second : NormAt z (q+2) y

variable {T} (A : Trial T s a b p)

def Trial.cost : ℝ :=
  a*b*(weight s A.q * (T.d s a b - T.d A.q a b) +
    (1-weight s A.q) * (T.d s a b - T.d (A.q+2) a b))

def Trial.exit (m v : ℝ) : Prop :=
  (m = A.q ∧ v = m*(A.x-a*b*T.pressure m a b)) ∨
  (m = A.q+2 ∧ v = m*(A.y-a*b*T.pressure m a b))

theorem Trial.loss (ha : 2 ≤ a) (hb : 2 ≤ b) {d : ℝ} (hd : 0 ≤ d) :
    d*A.cost ≤ d*(a-1)*(b-1)*n/(2*s^2) := by
  have e : T.d s a b ≤ T.d (A.q+2) a b :=
    sub_le_sub_left (T.mono (by linarith [A.min,A.lo]) A.hi (by linarith) (by linarith)
      A.side A.upper A.left A.right) _
  unfold Trial.cost
  rw [← mul_assoc,← mul_assoc]
  exact axis A.min A.lo A.hi ha hb T.nn hd
    (T.upper A.min ha hb A.lower A.left A.right)
    (T.sec A.min A.lo ha hb A.lower A.side A.left A.right) e

theorem Trial.select :
    ∃ m v, A.exit m v ∧ 2 ≤ m ∧ T.allowed m ∧ p ≤ v/m+A.cost := by
  have x := A.trace.normalized (A.min.trans A.lo)
    (T.spectrum _ _ _ A.side A.left A.right)
    (even_interpolate A.first A.second A.min A.lo A.hi)
  obtain ⟨w,g,_⟩ := interpolation A.min A.lo A.hi
  let i := A.x-a*b*T.pressure A.q a b
  let j := A.y-a*b*T.pressure (A.q+2) a b
  have y := choose (A := i) (B := j)
    (X := a*b*(T.d s a b-T.d A.q a b)) (Y := a*b*(T.d s a b-T.d (A.q+2) a b)) w g
  have z : p ≤ max i j + A.cost := by
    unfold Trial.cost ThermalGrid.d
    unfold ThermalGrid.d at y
    unfold i j at y ⊢
    linarith only [x,y]
  rcases le_total j i with e|e
  · refine ⟨_,_,Or.inl ⟨rfl,rfl⟩,A.min,A.lower,?_⟩
    rw [mul_div_cancel_left₀ _ (by linarith [A.min] : A.q ≠ 0)]
    rwa [max_eq_left e] at z
  · refine ⟨_,_,Or.inr ⟨rfl,rfl⟩,by linarith [A.min],A.upper,?_⟩
    rw [mul_div_cancel_left₀ _ (by linarith [A.min] : A.q+2 ≠ 0)]
    rwa [max_eq_right e] at z

end
end YMCS.StripPrice
