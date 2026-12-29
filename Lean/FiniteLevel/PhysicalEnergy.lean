import PhysicalAlternate
/-!
# All fixed positive limiting periods and every signed integer level
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

lemma Family.higher (q : Family lmt W b L) (p : Prices 1 D) (k : ℤ) (a : 1 ≤ d) :
    Tendsto (fun i => indexAt (W i) k (b i) (Mirror.fee k D) (d+1)) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have h : (0:ℝ) < min 1 (ε/4) := lt_min one_pos (by positivity)
  obtain ⟨H,y,t⟩ := small_box q.live h
  have w := provide q.escapes y
  have f := (q.rate_limit w).eventually_lt_const t
  have g := Metric.tendsto_nhds.mp (q.difference w p k d) _ (half_pos e)
  filter_upwards [f,g,w.prepaid] with i v u r
  rw [dist_zero_right] at u ⊢
  let A := W i
  let J := alternative (b i) H
  let c := Mirror.fee k D
  have b' : 0 < volumeRate A J := div_pos (frac_pos _ _) (frac_pos _ _)
  have v' : volumeRate A J < min 1 (ε/4) := v
  have t₁ : volumeRate A J ^ d ≤ volumeRate A J := by
    simpa only [pow_one] using pow_le_pow_of_le_one b'.le (lt_min_iff.mp v').1.le a
  have y' : ‖(volumeRate A J:ℂ)^d * indexAt J k (b i) c (d+1)‖ < ε/2 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b']
    exact (mul_le_mul t₁ ((regular r p k).cost (d+1)) (norm_nonneg _) b'.le).trans_lt
      (by linarith only [(lt_min_iff.mp v').2])
  exact (sub_lt_sub_iff_right _).mp ((norm_sub_norm_le _ _).trans_lt u |>.trans_le
    (show ε/2 ≤ ε - ‖(volumeRate A J:ℂ)^d * indexAt J k (b i) c (d+1)‖ by
      linarith only [y']))

theorem Family.regime (q : Family lmt W b L) (k : ℤ) : Regime lmt W k b := by
  refine ⟨q.prepaid,q.large,fun d a δ e => ?_⟩
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  have v : 0 < (96*exp (Mirror.fee k D))^d * d.factorial := by positivity
  have f := q.higher p k (show 1 ≤ d-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at f
  filter_upwards [q.good,Metric.tendsto_nhds.mp f _ (div_pos e v)] with i g y
  rwa [dist_zero_right,scale_eq _ _ g.2.pos,div_lt_div_iff_of_pos_right v] at y

#print axioms Family.higher
#print axioms Family.regime

end Physical

end YMCS.Marked.FiniteLevel.Flow
