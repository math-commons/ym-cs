import PeriodicShell
/-!
# The local singular sum for exponent 5/2
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum (gap)
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

def order : ℝ := 5 / 2
lemma order_pos : 0 < order := by norm_num [order]

lemma order_eq {x : ℝ} (h : 0 < x) : x^order = x^2 * √x := by
  rw [show order = (2:ℕ) + (1:ℝ)/2 by norm_num [order],Real.rpow_add h,
    Real.rpow_natCast,Real.sqrt_eq_rpow]

lemma sqrt_step (a : ℝ) (h : 0 ≤ a) : 1 / √(a+1) ≤ 2 * (√(a+1)-√a) := by
  apply (div_le_iff₀ (by positivity : 0 < √(a+1))).mpr
  nlinarith [sq_nonneg (√(a+1)-√a),Real.sq_sqrt h,Real.sq_sqrt (by linarith : 0 ≤ a+1)]

lemma bump_term {t n : ℕ} (h : n < t) :
    8 * ((n:ℝ)+1)^2 * bump order t n ≤
      (16 * (2*(t:ℝ))^order) * (√((n:ℝ)+1) - √(n:ℝ)) := by
  have a : (n:ℝ) < t := by exact_mod_cast h
  have b : (n:ℝ)+1 ≤ t := by exact_mod_cast h
  have u : 0 < (n:ℝ)+1 := by positivity
  have f : 1 + (t:ℝ)/(1+n) ≤ (2*t)/((n:ℝ)+1) := by
    rw [add_comm 1 (n:ℝ)]
    field_simp
    linarith
  rw [bump,if_pos a]
  calc
    _ ≤ 8 * ((n:ℝ)+1)^2 * ((2*t)/((n:ℝ)+1))^order := by
      gcongr
      exact order_pos.le
    _ = 8 * (2*(t:ℝ))^order * (1/√((n:ℝ)+1)) := by
      rw [Real.div_rpow (by positivity) u.le,order_eq u]
      have z : 0 < √((n:ℝ)+1) := by positivity
      field_simp
    _ ≤ _ := by
      have c := mul_le_mul_of_nonneg_left (sqrt_step n (by positivity))
        (show 0 ≤ 8 * (2*(t:ℝ))^order by positivity)
      linarith only [c]

def volume : ℝ := 16 * (2:ℝ)^order
lemma volume_pos : 0 < volume := by unfold volume; positivity

theorem bump_sum (x : Site N) {t : ℕ} (h : 0 < t) :
    ∑ y, bump order t (gap x y) ≤ volume * (t:ℝ)^3 := by
  have ht : (0:ℝ) < t := by positivity
  let S := univ.image (radius x)
  let f (i : ℕ) := 8 * ((i:ℝ)+1)^2 * bump order t i
  refine (by_shell x (bump order t) (fun _ h => bump_nonneg ht h)).trans ?_
  change ∑ i ∈ S, f i ≤ _
  have e : ∑ i ∈ S, f i = ∑ i ∈ S.filter (· < t), f i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi a
    have b : ¬(i:ℝ) < t := by exact_mod_cast (fun p => a (mem_filter.mpr ⟨hi,p⟩) : ¬i<t)
    simp only [f,bump,if_neg b,mul_zero]
  rw [e]
  calc
    _ ≤ ∑ i ∈ range t, f i := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_filter.mp hi).2) ?_
      exact fun i _ _ => mul_nonneg (by positivity) (bump_nonneg ht (by positivity))
    _ ≤ ∑ i ∈ range t, (16 * (2*(t:ℝ))^order) * (√((i:ℝ)+1) - √(i:ℝ)) :=
      sum_le_sum fun _ hi => bump_term (mem_range.mp hi)
    _ = _ := by
      rw [← mul_sum]
      have z := sum_range_sub (fun i => √(i:ℝ)) t
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] at z
      rw [z,Real.mul_rpow (by norm_num) ht.le,order_eq ht,volume]
      have y := Real.sq_sqrt ht.le
      calc
        _ = 16 * (2:ℝ)^order * (t:ℝ)^2 * √(t:ℝ)^2 := by ring
        _ = _ := by rw [y]; ring

#print axioms bump_term
#print axioms bump_sum

end YMCS.CloverTail.Spatial
end
