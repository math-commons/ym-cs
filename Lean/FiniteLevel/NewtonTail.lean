import NewtonMajorant
/-!
# A linear tail bound from geometrically accurate moments
This proves the estimate used in Section 4 of translated-trace.md without
taking roots of a perturbed polynomial or expanding an infinite product.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset
variable {w Q : ℕ → ℝ} {s : Finset ℕ} {r n : ℕ} {h : ℝ}

lemma extend_draw (a : UnitList w) (m : ℕ) (e : s ⊆ range (r+m))
    (b : m+n ≤ s.card) :
    (∑ i ∈ range m, w (i+r)) * elem w n s ≤ ((n:ℝ)+1) * elem w (n+1) s := by
  induction n generalizing s with
  | zero =>
    rw [← unroll]
    simpa only [elem,mul_one] using retained a e (show m ≤ s.card by omega)
  | succ n ih =>
    have v (i : ℕ) (p : i ∈ s) :=
      mul_le_mul_of_nonneg_left
        (ih ((erase_subset i s).trans e) (by rw [card_erase_of_mem p]; omega)) (a.nn i)
    have k := sum_le_sum v
    simp only [mul_left_comm (w _) (∑ i ∈ range m, w (i+r)),mul_left_comm (w _) ((n:ℝ)+1)] at k
    rw [← mul_sum,← mul_sum,unroll,unroll] at k
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    exact (by convert k using 1; ring)

theorem append_tail (a : UnitList w) (p : n ≤ r) :
    (∑' i, w (i+r)) * u w n ≤ ((n:ℝ)+1) * u w (n+1) := by
  have z := (summable_nat_add_iff r).mpr a.sum
  have y : Tendsto (fun m : ℕ => r+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m r) tendsto_id
  exact le_of_tendsto_of_tendsto'
    (z.hasSum.tendsto_sum_nat.mul ((u_limit a n).comp y))
    (((u_limit a (n+1)).comp y).const_mul _) fun m =>
      extend_draw a m (Finset.Subset.refl _) (by rw [card_range]; change m+n ≤ r+m; omega)

lemma major_dominated (a : UnitList w) (b : 0 ≤ h)
    (large : 2*((r:ℝ)+1)*h < ∑' i, w (i+r)) (p : n ≤ r+1) :
    0 < u w n ∧ major h (u w) n < 2*u w n := by
  induction n with
  | zero => simp [u,coefficient,major]
  | succ n ih =>
    obtain ⟨j,z⟩ := ih (by omega)
    have m : n ≤ r := by omega
    have q := Nat.cast_le (α:=ℝ) |>.mpr m
    have y : 2*h*u w n < u w (n+1) := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (n:ℝ)+1)
      have e : 2*((n:ℝ)+1)*h < ∑' i, w (i+r) := by
        linarith only [large,mul_le_mul_of_nonneg_right q b]
      linarith only [append_tail a m,mul_lt_mul_of_pos_right e j]
    rw [major]
    exact ⟨lt_of_le_of_lt (by positivity) y,by linarith only [y,mul_le_mul_of_nonneg_left z.le b]⟩

theorem stable_tail (a : UnitList w) (b : 0 ≤ h) (z : coefficient Q (r+1) = 0)
    (e : ∀ m, 0 < m → m ≤ r+1 → |Q m - moments w m| ≤ h^m) :
    (∑' i, w (i+r)) ≤ 2*((r:ℝ)+1)*h := by
  by_contra! g
  have t := (major_dominated a b g (n:=r+1) le_rfl).2
  have y := perturb (Q:=fun m => Q m - moments w m) b a e
  have k : (fun j => moments w j + (Q j - moments w j)) = Q := by
    funext m; ring
  rw [k,z,zero_sub,abs_neg,abs_of_nonneg (u_nn a _)] at y
  linarith only [t,y]

theorem compare_r (a : UnitList w) (b : 0 ≤ h) (v : ℕ → ℝ)
    (e : ∀ m, 0 < m → m ≤ r+1 → |power v (range r) m - moments w m| ≤ h^m) :
    (∑' i, w (i+r)) ≤ 2*((r:ℝ)+1)*h := by
  refine stable_tail a b ?_ e
  rw [finite_newton]
  exact Slab.elem_short _ _ _ (by omega)

#print axioms extend_draw
#print axioms append_tail
#print axioms major_dominated
#print axioms stable_tail
#print axioms compare_r

end FiveBox
end YMCS.Marked.FiniteLevel
