import BandIff

/-!
# An upper bound on purity using only the first and the d-th heat weights
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}

/-- For the remaining indices only the upper bound by B is used. -/
lemma square_sum_bound (d : ℕ) (h : ∀ i, 0 ≤ W i) (g : Antitone W)
    (a : HasSum W C) (v : HasSum (fun i => W i^2) D) :
    D + d*W (d-1)*W 0 ≤ (W (d-1)+W 0)*C := by
  let f := fun i : ℕ => if i ∈ range d then W (d-1)*W 0 else 0
  have w : HasSum f (d*W (d-1)*W 0) := by
    have b : HasSum f (∑ i ∈ range d, f i) := hasSum_sum_of_ne_finset_zero (s:=range d) (f:=f)
      (fun i j => by simp only [f,if_neg j])
    rw [sum_congr (g:=fun _ => W (d-1)*W 0) rfl
      (fun i j => by simp only [f,if_pos j]),sum_const,card_range,nsmul_eq_mul,← mul_assoc] at b
    exact b
  refine hasSum_le ?_ (v.add w) (a.mul_left _)
  intro i
  dsimp [f]
  have l := g (Nat.zero_le i)
  split_ifs with b
  · have r := g (show i ≤ d-1 by have := mem_range.mp b; omega)
    linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)]
  have z := mul_nonneg (h i) (sub_nonneg.mpr l)
  linarith only [z,mul_nonneg (h i) (h (d-1))]

lemma range_purity (d : ℕ) (h : ∀ i, 0 ≤ W i) (g : Antitone W)
    (a : HasSum W C) (v : HasSum (fun i => W i^2) D)
    (l : 0 < W 0) (w : 0 ≤ e) (r : W 0 ≤ (1+e)*W (d-1)) :
    d*D ≤ (1+e^2/4)*C^2 := by
  have i : 0 < W (d-1) := pos_of_mul_pos_right (l.trans_le r) (by positivity)
  have j := g (Nat.zero_le (d-1))
  have k := square_sum_bound d h g a v
  have s : 4*W (d-1)*W 0*(d*D) ≤ (W (d-1)+W 0)^2*C^2 := by
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ 4*(d:ℝ)*W (d-1)*W 0 by positivity),
      sq_nonneg ((W (d-1)+W 0)*C - 2*(d:ℝ)*W (d-1)*W 0)]
  have z : (W (d-1)+W 0)^2 ≤ 4*W (d-1)*W 0*(1+e^2/4) := by
    have x : W 0 - W (d-1) ≤ e * W (d-1) := by linarith only [r]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr j) x 2,
      mul_le_mul_of_nonneg_left j (show 0 ≤ e^2*W (d-1) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*W (d-1)*W 0 by positivity)
  exact s.trans ((mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans_eq (by ring))

lemma range_log (h : HeatList f X) (p : 0 < d) (w : 0 ≤ e)
    (r : X 0 ≤ (1+e)*X (d-1)) :
    -((d:ℝ)*e^2/4) ≤ (2*f 1 - f 2 - log d)*d := by
  have a := h.2.2 _ one_pos
  have b := h.2.2 _ (by norm_num : (0:ℝ)<2)
  simp only [rpow_one] at a
  simp only [Real.rpow_two] at b
  have c := range_purity d h.1 h.2.1 a b h.top w r
  have u : exp (log d + f 2 - 2*f 1) ≤ 1+e^2/4 := by
    rwa [exp_sub,exp_add,exp_log (by exact_mod_cast p : 0 < (d:ℝ)),two_mul,exp_add,← sq,
      div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ((add_one_le_exp _).trans u)
    (Nat.cast_nonneg (α:=ℝ) d)]

#print axioms square_sum_bound
#print axioms range_purity
#print axioms range_log

end YMCS.Five.Exterior.Slab.Band
