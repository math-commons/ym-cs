import ExteriorList
/-! A small normalized exterior coefficient forces an absolute bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

lemma large_mass (h : UnitList w) (hp : 0 < p) (a : (p:ℝ) < mass w) :
    (mass w / (p:ℝ)) ^ p ≤ u w p := by
  have c : (0:ℝ) < p := by exact_mod_cast hp
  have t : Tendsto (fun n => ∑ i ∈ range n, w i) atTop (𝓝 (mass w)) :=
    h.sum.hasSum.tendsto_sum_nat
  refine le_of_tendsto ((t.div_const (p:ℝ)).pow p) ?_
  filter_upwards [t.eventually (lt_mem_nhds a)] with n hn
  refine (mass_lower h.nn (at_most h) ((one_le_div c).mpr hn.le) ?_).trans (elem_le h p n)
  exact le_of_eq (mul_div_cancel₀ _ c.ne')

theorem mass_le (h : UnitList w) (hp : 0 < p) (a : u w p ≤ 1) : mass w ≤ p := by
  by_contra! b
  have c : (0:ℝ) < p := by exact_mod_cast hp
  have d := one_lt_pow₀ ((one_lt_div c).mpr b) hp.ne'
  exact d.not_ge ((large_mass h hp b).trans a)

theorem unscale (h : UnitList w) (hp : 0 < p) (he : 0 ≤ ε) (e : ε < 1)
    (a : u w p ≤ (mass w / (p:ℝ)) ^ p * ε) :
    mass w ≤ p ∧ u w p ≤ ε := by
  have c : (0:ℝ) < p := by exact_mod_cast hp
  have b : 0 < mass w := lt_of_lt_of_le one_pos (mass_one h)
  have v : mass w ≤ p := by
    by_contra! d
    exact (large_mass h hp d).not_gt (a.trans_lt
      (mul_lt_of_lt_one_right (by positivity) e))
  exact ⟨v,a.trans (mul_le_of_le_one_left he
    (pow_le_one₀ (by positivity) ((div_le_one c).mpr v)))⟩

lemma newton_scale (P : ℕ → ℝ) (z : ℝ) (n m : ℕ) :
    newton (fun j => z^j * P j) n m = z^(n+m)*newton P n m := by
  induction n generalizing m with
  | zero => simp [newton]
  | succ n ih =>
    rw [newton,newton,ih,ih,show n+(m+1)=n+1+m by omega,pow_add z (n+1) m]
    ring

theorem scale_input (P : ℕ → ℝ) (z : ℝ) (p : ℕ) :
    coefficient (fun j => z^j * P j) p = z^p*coefficient P p := by
  cases p
  · simp [coefficient]
  rw [coefficient,coefficient,newton_scale,mul_div_assoc]

lemma power_agree {P Q : ℕ → ℝ} (n m : ℕ) (hm : 0 < m)
    (h : ∀ j, 0 < j → j ≤ n+m → P j = Q j) :
    newton P n m = newton Q n m := by
  induction n generalizing m with
  | zero => exact h m hm (by omega)
  | succ n ih =>
    rw [newton,newton,h m hm (by omega),ih 1 one_pos (fun j b _ => h j b (by omega)),
      ih (m+1) (by omega) (fun j b _ => h j b (by omega))]

lemma coefficient_agree {P Q : ℕ → ℝ} (p : ℕ)
    (h : ∀ j, 0 < j → j ≤ p → P j = Q j) :
    coefficient P p = coefficient Q p := by
  cases p
  · rfl
  rw [coefficient,coefficient,power_agree _ _ one_pos h]

end Exterior
end YMCS.Five
end
