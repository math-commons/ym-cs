import TorusRefinements

/-! Two unrelated pure refinements can use odd block sizes throughout. -/
namespace YMCS.Torus.Refinements

theorem coprime_logs {l m : ℕ} (hl : 1 < l) (hm : 1 < m)
    (h : Nat.Coprime l m) :
    Irrational (Real.log (l : ℝ) / Real.log (m : ℝ)) := by
  have pl : 1 < (l : ℝ) := by exact_mod_cast hl
  have pm : 1 < (m : ℝ) := by exact_mod_cast hm
  rintro ⟨q, hq⟩
  have pos : (0 : ℝ) < q := by rw [hq]; exact div_pos (Real.log_pos pl) (Real.log_pos pm)
  have pnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast pos)
  have ncast : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg pnum.le
  rw [Rat.cast_def] at hq
  have den : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have eq : (l : ℝ)^q.den = (m : ℝ)^q.num.toNat := by
    apply Real.log_injOn_pos
    · exact pow_pos (lt_trans zero_lt_one pl) _
    · exact pow_pos (lt_trans zero_lt_one pm) _
    rw [Real.log_pow, Real.log_pow, ncast]
    have e := (div_eq_div_iff den (Real.log_pos pm).ne').mp hq
    linarith
  have powers : l^q.den = m^q.num.toNat := by exact_mod_cast eq
  have c := h.pow q.den q.num.toNat
  rw [← powers, Nat.coprime_self] at c
  exact (hl.trans_le (Nat.le_self_pow q.den_pos.ne' _)).ne c.symm

theorem odd_blocks (L : ℝ) :
    ∃ l m : ℕ+, 3 ≤ l.val ∧ 3 ≤ m.val ∧ L < l.val ∧ L < m.val ∧
      Odd l.val ∧ Odd m.val ∧ Nat.Coprime l.val m.val := by
  obtain ⟨a,ha⟩ := exists_nat_gt L
  let l := 2*a+3
  have w : Odd l := ⟨a+1,by dsimp [l]; omega⟩
  have r : 3 ≤ l := by dsimp [l]; omega
  refine ⟨⟨l,by omega⟩,⟨l+2,by omega⟩,r,show 3 ≤ l+2 by omega,
    ha.trans_le (Nat.cast_le.mpr (show a ≤ l by dsimp [l]; omega)),
    ha.trans_le (Nat.cast_le.mpr (show a ≤ l+2 by dsimp [l]; omega)),w,
    ⟨a+2,by change l+2 = _; dsimp [l]; omega⟩,?_⟩
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr w)

end YMCS.Torus.Refinements
