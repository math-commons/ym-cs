import StripLast
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}
variable (T : ThermalGrid n)

variable {T} {t u : ℝ}

/-- The data needed from the strip construction for a *single* cell.
The first two steps are in decreasing order of target lengths. -/
structure Single (T : ThermalGrid n) (p q : ℝ) where
  s : ℝ
  t : ℝ
  u : ℝ
  min : 2 ≤ u
  mid : u ≤ t
  max : t ≤ s
  first : Trial T s t u p
  next : ∀ m v, first.exit m v → ∃ B : Trial T t m u v,
    ∀ j w, B.exit j w → Nonempty (Last T u m j w q)

theorem Single.eighth (A : Single T p q) :
    (exp p)^8 ≤ exp (11*n)*q := by
  obtain ⟨m,v,e,hm,_,a⟩ := A.first.select
  obtain ⟨B,r⟩ := A.next m v e
  obtain ⟨j,w,f,hj,_,b⟩ := B.select
  obtain ⟨L⟩ := r j w f
  have c := L.reduce A.min hm hj
  have i : 0 < m := by linarith
  have t := three_axes A.min A.mid A.max hm T.nn
    (A.first.loss (A.min.trans A.mid) A.min (by norm_num : (0:ℝ) ≤ 1))
    (B.loss hm A.min (by positivity : (0:ℝ) ≤ 1/m))
    (le_refl (g A.u*n - n/8))
  rw [one_mul,one_div,inv_mul_eq_div] at t
  have u := div_le_div_of_nonneg_right b i.le
  rw [add_div] at u
  have z : 8*p ≤ 11*n + (2*L.C-8*T.pressure 2 2 2) := by
    linarith only [a,u,c,t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left L.dominates (exp_pos _).le)
  rw [← exp_add,← exp_nat_mul]
  exact exp_le_exp.mpr (by norm_num; exact z)

/-- The zero case never uses logarithms of the tested trace. -/
def Transfer (n p q : ℝ) :=
  (p = 0 ∧ 0 ≤ q) ∨
    ∃ (T : ThermalGrid n) (v : ℝ), exp v = p ∧ Nonempty (Single T v q)

theorem Transfer.bound (d : Transfer n p q) : p^8 ≤ exp (11*n)*q := by
  rcases d with ⟨rfl,h⟩|⟨_,_,rfl,⟨A⟩⟩
  · rw [zero_pow (by decide : 8 ≠ 0)]
    exact mul_nonneg (exp_pos _).le h
  · exact A.eighth

end
end YMCS.StripPrice
