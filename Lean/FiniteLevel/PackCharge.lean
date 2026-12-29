import PackGrid
/-!
# Crossed heat panel with compressed extrapolation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

def charge (r : ℕ) := loss r (degree r) * (degree r)^(r+1)

lemma loss_one (r : ℕ) : 1 ≤ loss r (degree r) := by
  have d := degree_one r
  have a := one_le_pow₀ d (n := r+1)
  have u := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := hops r)
  have l := one_le_pow₀ (show 1 ≤ 2*degree r+2 by linarith) (n := r)
  unfold loss
  exact (one_le_mul_of_one_le_of_one_le u (a.trans (le_add_of_nonneg_right (zero_le_one.trans l)))).trans
    (le_add_of_nonneg_right (zero_le_one.trans l))

lemma charge_one (r : ℕ) : 1 ≤ charge r :=
  one_le_mul_of_one_le_of_one_le (loss_one r) (one_le_pow₀ (degree_one r))

variable (v : Panel)

lemma remove_scale (hs : 0 < s) (he : 0 ≤ ε) (e : charge r * ε < 1)
    (h : |coefficient (v.val s) (r+1)| ≤ loss r (degree r) * ε) :
    u (thermal (v.A s) 1) (r+1) ≤ charge r * ε := by
  have d := one_pos.trans_le (degree_one r)
  have g := one_pos.trans_le (loss_one r)
  have l := v.positive_scale hs
  have q := thermal_list (v.row s hs) one_pos
  refine (unscale q (by omega : 0 < r+1) (mul_nonneg
    (zero_le_one.trans (charge_one r)) he) e ?_).2
  apply le_of_mul_le_mul_left _ (pow_pos l (r+1))
  rw [← v.coeff hs,← degree_cast]
  refine ((le_abs_self _).trans h).trans ?_
  have b := v.one_le hs
  rw [v.first_id hs] at b
  have a := one_le_pow₀ b (n := r+1)
  refine (le_mul_of_one_le_left (mul_nonneg g.le he) a).trans ?_
  unfold charge
  rw [div_pow,mul_pow]
  field_simp
  exact le_of_eq (by ring)

theorem widen (hr : 0 < r) (he : 0 ≤ ε) (e : charge r * ε < 1)
    (a : ∀ m : ℕ, 0 < m → m ≤ r+1 → u (thermal (v.D m) 1) (r+1) ≤ ε)
    (h : ∀ s ∈ Set.Icc 1 (2*degree r), u (thermal (v.A s) 1) (r+1) ≤ ε)
    (hs : s ∈ Set.Icc 1 (4*degree r)) :
    u (thermal (v.A s) 1) (r+1) ≤ charge r * ε := by
  have d := degree_one r
  have l := le_mul_of_one_le_left he (charge_one r)
  have q := l.trans e.le
  rcases le_or_gt s (2*degree r) with b|b
  · exact (h s ⟨hs.1,b⟩).trans l
  have y := a 1 one_pos (by omega)
  rw [Nat.cast_one] at y
  refine remove_scale v (one_pos.trans_le hs.1) he e
    (Pack.extend_poly hr (one_pos.trans_le d) he v.val (v.nodes r) (v.nodes_ok r)
      (fun _ t _ u j => v.truncate t.1 u q (a _ u j))
      (fun z hz => v.input_bound (d.trans hz.1) (y.trans q)
        (h z ⟨d.trans hz.1,hz.2⟩)) b hs.2)

#print axioms loss_one
#print axioms charge_one
#print axioms remove_scale
#print axioms widen
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
