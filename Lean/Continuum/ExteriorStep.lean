import ExteriorTruncate
/-! Stable one-side extension for a general crossed family, allowing
the ground energy and the rank below the chosen ceiling to change. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

def cost (r : ℕ) := grow r (degree r) * (degree r)^(r+1)

lemma grow_one (r : ℕ) : 1 ≤ grow r (degree r) := by
  have d := degree_one r
  have a := one_le_pow₀ d (n := r+1)
  have u := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := stride r)
  have l := one_le_pow₀ (show 1 ≤ 2*degree r+2 by linarith) (n := r)
  unfold grow
  exact (one_le_mul_of_one_le_of_one_le u (a.trans (le_add_of_nonneg_right (zero_le_one.trans l)))).trans
    (le_add_of_nonneg_right (zero_le_one.trans l))

lemma cost_one (r : ℕ) : 1 ≤ cost r :=
  one_le_mul_of_one_le_of_one_le (grow_one r) (one_le_pow₀ (degree_one r))

namespace Panel
variable (v : Panel)

lemma positive_scale (hs : 0 < s) : 0 < v.scale s :=
  div_pos (v.row s hs).top (rpow_pos_of_pos v.pos _)

lemma input_bound (hs : 1 ≤ s)
    (a : u (thermal (v.D 1) 1) (r+1) ≤ 1)
    (h : u (thermal (v.A s) 1) (r+1) ≤ ε) :
    |coefficient (v.val s) (r+1)| ≤ degree r ^ (r+1) * ε := by
  have t := one_pos.trans_le hs
  have q := thermal_list (v.row s t) one_pos
  have p := v.positive_scale t
  have b : v.scale s ≤ degree r := by
    have j := (v.first_upper hs).trans (mass_le
      (thermal_list (v.col 1 one_pos) one_pos) (by omega : 0 < r+1) a)
    rw [v.first_id t,← degree_cast] at j
    exact (le_mul_of_one_le_right p.le (mass_one q)).trans j
  rw [v.coeff t,abs_of_nonneg (mul_nonneg (pow_nonneg p.le _) (u_nn q _))]
  exact mul_le_mul (pow_le_pow_left₀ p.le b _) h (u_nn q _) (pow_nonneg (p.le.trans b) _)

lemma restore (hs : 0 < s) (he : 0 ≤ ε) (e : cost r * ε < 1)
    (h : |coefficient (v.val s) (r+1)| ≤ grow r (degree r) * ε) :
    u (thermal (v.A s) 1) (r+1) ≤ cost r * ε := by
  have d := one_pos.trans_le (degree_one r)
  have g := one_pos.trans_le (grow_one r)
  have l := v.positive_scale hs
  have q := thermal_list (v.row s hs) one_pos
  refine (unscale q (by omega : 0 < r+1) (mul_nonneg
    (zero_le_one.trans (cost_one r)) he) e ?_).2
  apply le_of_mul_le_mul_left _ (pow_pos l (r+1))
  rw [← v.coeff hs,← degree_cast]
  refine ((le_abs_self _).trans h).trans ?_
  have b := v.one_le hs
  rw [v.first_id hs] at b
  have a := one_le_pow₀ b (n := r+1)
  refine (le_mul_of_one_le_left (mul_nonneg g.le he) a).trans ?_
  unfold cost
  rw [div_pow,mul_pow]
  field_simp
  exact le_of_eq (by ring)

theorem step (hr : 0 < r) (he : 0 ≤ ε) (e : cost r * ε < 1)
    (a : ∀ m : ℕ, 0 < m → m ≤ r+1 → u (thermal (v.D m) 1) (r+1) ≤ ε)
    (h : ∀ s ∈ Set.Icc 1 (2*degree r), u (thermal (v.A s) 1) (r+1) ≤ ε)
    (hs : s ∈ Set.Icc 1 (4*degree r)) :
    u (thermal (v.A s) 1) (r+1) ≤ cost r * ε := by
  have d := degree_one r
  have l := le_mul_of_one_le_left he (cost_one r)
  have q := l.trans e.le
  rcases le_or_gt s (2*degree r) with b|b
  · exact (h s ⟨hs.1,b⟩).trans l
  have y := a 1 one_pos (by omega)
  rw [Nat.cast_one] at y
  refine v.restore (one_pos.trans_le hs.1) he e
    (extend_poly hr (one_pos.trans_le d) he v.val (v.nodes r) (v.nodes_ok r)
      (fun _ t _ u j => v.truncate t.1 u q (a _ u j))
      (fun z hz => v.input_bound (d.trans hz.1) (y.trans q)
        (h z ⟨d.trans hz.1,hz.2⟩)) b hs.2)

end Panel

end Exterior
end YMCS.Five
end
