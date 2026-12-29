import LightMass
/-!
# Quadratic stability of the retained mass at the second time
Three one-sided readings bound the light modes linearly at time one.
By time two the price of losing them is quadratic.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace
namespace SingleCut
variable {Z w : ℕ → ℝ} {d k : ℕ} {a e : ℝ}

structure LocalBudget (Z : ℕ → ℝ) (d : ℕ) (a e : ℝ) : Prop where
  one : Z 1 ≤ d+a
  two : (d:ℝ)-e ≤ Z 2
  three : Z 3 ≤ d+a
  width : e ≤ a
  small : a ≤ 1/16

lemma LocalBudget.curve (v : LocalBudget Z d a e) (h : Padded Z w) :
    HasSum (fun i => w i * (w i - 1)^2) (Z 3 - 2*Z 2 + Z 1) ∧
    Z 3 - 2*Z 2 + Z 1 ≤ 4*a :=
  ⟨by simpa only [pow_one] using curvature_sum h one_pos,
   by linarith only [v.one,v.two,v.three,v.width]⟩

theorem LocalBudget.light (v : LocalBudget Z d a e) (h : Padded Z w)
    (i : ℕ) : w (i+d) < 1/2 := by
  by_contra! u
  have z : HasSum (fun j => countPoly (w j)) (2*Z 1-Z 2+2*(Z 3-2*Z 2+Z 1)) :=
    (((Stress.padded_linear h).mul_left 2).sub (h.2.2 2 two_pos)).add
      ((v.curve h).1.mul_left 2)
  have r : (d:ℝ)+1 ≤ 2*Z 1-Z 2+2*(Z 3-2*Z 2+Z 1) := by
    calc
      _ = ∑ _j ∈ range (d+1), (1:ℝ) := by simp
      _ ≤ ∑ j ∈ range (d+1), countPoly (w j) := by
        apply sum_le_sum
        intro j q
        have := mem_range.mp q
        exact poly_heavy (u.trans (h.2.1 (by omega)))
      _ ≤ _ := (z.summable.sum_le_tsum _ (fun j _ => poly_nn (h.1 j))).trans_eq z.tsum_eq
  linarith only [r,v.one,v.two,v.width,v.small,(v.curve h).2]

theorem LocalBudget.omitted (v : LocalBudget Z d a e) (h : Padded Z w) :
    (∑' i, w (i+d)) ≤ 16*a := by
  obtain ⟨m,n⟩ := v.curve h
  have y := (summable_nat_add_iff d).mpr (Stress.padded_linear h).summable
  refine le_trans (b:=4*(Z 3 - 2*Z 2 + Z 1)) ?_ (by linarith only [n])
  rw [← (m.mul_left 4).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj (fun i => i+d) (fun _ _ k => Nat.add_right_cancel k)
    (fun j _ => mul_nonneg (by norm_num) (mul_nonneg (h.1 _) (sq_nonneg _)))
    (fun i => light_term (h.1 _) (v.light h i).le) y (m.mul_left 4).summable

theorem LocalBudget.kept (v : LocalBudget Z d a e) (h : Padded Z w) :
    (d:ℝ) - e - (16*a)^2 ≤ ∑ i ∈ range d, w i^2 := by
  have y := (summable_nat_add_iff d).mpr (Stress.padded_linear h).summable
  have p := (sum_power y (fun i => h.1 (i+d)) (by decide : 0 < 2)).trans
    (pow_le_pow_left₀ (tsum_nonneg fun i => h.1 (i+d)) (v.omitted h) 2)
  have u := h.2.2 2 two_pos
  have q := u.summable.sum_add_tsum_nat_add d
  rw [u.tsum_eq] at q
  linarith only [q,p,v.two]

end SingleCut

#print axioms SingleCut.LocalBudget.curve
#print axioms SingleCut.LocalBudget.light
#print axioms SingleCut.LocalBudget.omitted
#print axioms SingleCut.LocalBudget.kept

end FiveBox
end YMCS.Marked.FiniteLevel
