import AspectBare

/-!
# Read the band size from a single long period with a volume subtraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

def extra (P : Period → ℝ) (z K L : ℝ) := LimitRank.excess (Stress.rect P) z (K*L) L L

lemma extra_upper (V : Spectrum (Stress.rect P)) (u : 0 < L) (q : 1 ≤ K)
    (b : |ground V z L| ≤ ε) :
    extra P z K L ≤ cubeValue P z L + K*ε := by
  have h := (heat_estimate V u (le_mul_of_one_le_left u.le q)).2
  have i := mul_le_mul_of_nonneg_left (abs_le.mp b).2 (sub_nonneg.mpr q)
  unfold ground at i
  unfold extra LimitRank.excess cubeValue
  linarith only [h,i,(abs_nonneg _).trans b]

lemma extra_lower (V : Spectrum (Stress.rect P)) (u : 0 < L) (q : 0 < K)
    (a : 0 < d) (b : ∀ i < d, 0 < V.L L L i ∧ |L*(log (V.L L L i)-z*(L*L))| ≤ ε) :
    log d - K*ε ≤ extra P z K L := by
  have h := three V z (mul_pos q u) u u
  have m := h.first.summable.sum_le_tsum (range d) (fun i _ => h.nn i)
  rw [h.first.tsum_eq] at m
  apply exp_le_exp.mp
  rw [exp_sub,exp_log (by exact_mod_cast a : (0:ℝ) < d)]
  refine le_trans ?_ m
  rw [show (d:ℝ)/exp (K*ε) = ∑ _i ∈ range d, exp (-(K*ε)) by simp [exp_neg,div_eq_mul_inv]]
  refine sum_le_sum fun i e => ?_
  obtain ⟨v,j⟩ := b _ (mem_range.mp e)
  have w : 0 < weights V z (K*L) L L i :=
    div_pos (rpow_pos_of_pos v _) (exp_pos _)
  rw [← Real.log_le_log_iff (exp_pos _) w,log_exp,weights,log_div (rpow_pos_of_pos v _).ne'
    (exp_pos _).ne',log_rpow v,log_exp]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp j).1 q.le]

lemma value_identity (P : Period → ℝ) (L z : ℝ) (q : 0 < K) :
    K * cost (box P L) K = extra P z K L - cubeValue P z (K*L) / K^2 := by
  rw [cost_eq q,mul_div_cancel₀ _ q.ne']
  simp only [box,one_mul,extra,LimitRank.excess,cubeValue,Stress.rect]
  field_simp
  ring

#print axioms extra_upper
#print axioms extra_lower
#print axioms value_identity

end YMCS.Five.Exterior.Slab.AlongTime
