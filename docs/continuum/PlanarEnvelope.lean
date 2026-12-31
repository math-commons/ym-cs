import PlanarAmplitudes
/-!
# An integrable exponential majorant on the entire frequency plane
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

def major (x : Plane) := 96*exp (1/8) * exp (-(1/8)*‖x‖)

lemma norm_coord (h : i < D*n) (d : 0 < D) {s : ℝ} (hs : freq (D*n) i ≤ s) :
    |(index (D*n) i : ℝ)/D| ≤ n*√s := by
  have v := lap_nn ((index (D*n) i : ℝ)/(D*n:ℕ))
  have p : 0 ≤ s := le_trans v hs
  have l := (folded_low h).trans hs
  have q : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at h
  rw [Nat.cast_mul] at l
  field_simp at l
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt p]
  field_simp
  nlinarith [sq_nonneg (index (D*n) i:ℝ)]

lemma near {k : Pair} (h : k ∈ box (D*n)) (d : 0 < D) {x : Plane}
    (hx : x ∈ tile D (D*n) k) :
    ‖x‖ ≤ n*√(freq (D*n) k.1 + freq (D*n) k.2)+1 := by
  simp only [box,mem_product,mem_range] at h
  have a : 0 ≤ freq (D*n) k.1 := lap_nn _
  have b : 0 ≤ freq (D*n) k.2 := lap_nn _
  have p : (1:ℝ) ≤ D := by exact_mod_cast d
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) p
  rw [div_one] at u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have e : |corner D (D*n) k i| ≤ n*√(freq (D*n) k.1 + freq (D*n) k.2) := by
    fin_cases i
    · exact norm_coord h.1 d (le_add_of_nonneg_right b)
    · exact norm_coord h.2 d (le_add_of_nonneg_left a)
  have v := hx i (Set.mem_univ _)
  rw [abs_le] at e
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [v.1,v.2]

lemma absorb {w : ℝ} {x : Plane} (v : ‖x‖ ≤ w + 1) :
    (12*w+3)*exp (-w/4) ≤ major x := by
  have h : 12*w+3 ≤ 96*exp (w/8) := by linarith [Real.add_one_le_exp (w/8)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [major,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

lemma covered (b : Bool) (d : 4 ≤ D) (u : 2 ≤ n) {k : Pair} (h : k ∈ box (D*n))
    {x : Plane} (hx : x ∈ tile D (D*n) k) :
    ‖input b (D*n) n k‖ ≤ major x := by
  have r := near h (by omega) hx
  simp only [box,mem_product,mem_range] at h
  let y := freq (D*n) k.1
  let z := freq (D*n) k.2
  have p : 0 ≤ y := lap_nn _
  have q : 0 ≤ z := lap_nn _
  have a : y ≤ 4 := lap_le _
  have c : z ≤ 4 := lap_le _
  have t : 4*n ≤ D*n := Nat.mul_le_mul_right _ d
  have l : 0 < y+z → 4 ≤ (D*n:ℕ)*√(y+z) := by
    intro e
    rcases p.eq_or_lt with g|g
    · rw [← g,zero_add] at e ⊢
      exact folded_gap h.2 e
    exact (folded_gap h.1 g).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (le_add_of_nonneg_right q)) (by positivity))
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (absorb r)
  change |line b (D*n) n y z| ≤ (12*(n*√(y+z))+3)*_
  cases b
  · exact (even_decay p q a c u t l).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  change |filt y * filt z * Odd.gradient (y+z) (D*n) n| ≤ _
  have m := filt_range p a
  have j := filt_range q c
  rw [abs_mul,abs_of_nonneg (mul_nonneg m.1 j.1)]
  have w := mul_le_mul m.2 j.2 j.1 zero_le_one
  rw [one_mul] at w
  refine (mul_le_of_le_one_left (abs_nonneg _) w).trans
    ((gradient_decay (add_nonneg p q) (by linarith) u t l).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem plane_bound (b : Bool) : ∀ᶠ a in atTop, ∀ x, ‖plane b a x‖ ≤ major x := by
  filter_upwards [eventually_ge_atTop (4,2)] with a ha x
  by_cases h : ∃ k ∈ box (side a), x ∈ tile a.1 (side a) k
  · obtain ⟨k,hk,hx⟩ := h
    rw [plane,step_eq (by have := ha.1; omega) _ hk hx]
    exact covered b ha.1 ha.2 hk hx
  push Not at h
  rw [plane,step,sum_eq_zero (fun k hk => Set.indicator_of_notMem (h k hk) _),norm_zero]
  unfold major
  positivity

#print axioms plane_bound

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
