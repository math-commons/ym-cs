import AspectBound

/-!
# Ground energy summability controls the signed two-volume differences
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

lemma inv_ratio_sum (B : ℝ) : Summable (fun n => B / ratio n) := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (B/12)).congr fun n => ?_
  rw [div_pow,one_pow,ratio]
  ring

theorem EnergySeries.prices (s : EnergySeries V z R) (u : 0 < R) (p : 0 < g)
    (a : Candidate g k P) : series P R := by
  obtain ⟨B,b⟩ := s.cubes u p a
  have h : Summable (fun n => ground V z (length R n)) := s
  refine Summable.of_nonneg_of_le (bill_nn p a u) (fun n => ?_) (h.add (inv_ratio_sum B))
  have q : 1 ≤ ratio n := by linarith only [tall n]
  exact (s.bill_le u (long u n) q).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (b n) (zero_le_one.trans q)))

lemma series_of_bounded (u : 0 < R) (p : 0 < g) (a : Candidate g k P)
    (b : ∀ᶠ n in atTop, ratio n * bill P R n ≤ B) : series P R := by
  refine Summable.of_norm_bounded_eventually (inv_ratio_sum B) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with n t
  rw [Real.norm_eq_abs,abs_of_nonneg (bill_nn p a u n),
    le_div_iff₀ (by linarith only [tall n] : 0 < ratio n),mul_comm]
  exact t

#print axioms inv_ratio_sum
#print axioms EnergySeries.prices
#print axioms series_of_bounded

end YMCS.Five.Exterior.Slab.AlongTime
