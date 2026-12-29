import BellMatch
/-!
# All centered log coefficients above degree two vanish in a calibrated window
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

namespace Bell
variable {R h s a w : ℝ}

def term (N : Shape) (k : ℤ) (β h : ℝ) (d : ℕ) := Micro.coef (logTr N k β h) (1/32) d

lemma shrink (v : Control M k β h R) (j : 1 ≤ R) (p : 3 ≤ d) :
    R^2*‖term M k β h d‖ ≤ 2/R := by
  have u := v.log_disk.cost d
  have e : Micro.coef (logTr M k β h) (R/32) d = (R:ℂ)^d*term M k β h d := by
    unfold term Micro.coef
    rw [show R/32 = R*(1/32) by ring,Complex.ofReal_mul,mul_pow]
    ring
  rw [e,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg v.radius.le] at u
  rw [le_div_iff₀ v.radius]
  refine le_trans ?_ u
  rw [mul_right_comm,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ j p) (norm_nonneg _)

theorem Window.higher (w₁ : Window lmt W k b g) (q : Family lmt W b L) (p : 3 ≤ d) :
    Tendsto (fun i => term (W i) k (b i) (g i) d) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let R := 2+8/ε
  have j : 1 ≤ R := by unfold R;linarith [show 0 < 8/ε by positivity]
  have a := one_pos.trans_le j
  have u : 2/R < ε/4 := by
    rw [div_lt_iff₀ a]
    unfold R
    field_simp
    linarith
  obtain ⟨U,H,v,m,r⟩ := w₁.volume q R a
  have h : amount H / amount L ≤ 1 := by
    rw [m]
    exact one_div_le_one_div_of_le one_pos (one_le_pow₀ j) |>.trans (by norm_num)
  have z := (w₁.matching q v j h r).limit d
  have y := (q.rate_limit v).const_mul (R^2)
  rw [m,mul_one_div,div_self (pow_pos a _).ne'] at y
  filter_upwards [r,w₁.control q,
    y.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    Metric.tendsto_nhds.mp z (ε/4/R^2) (by positivity)] with i v' l o f
  rw [dist_zero_right,coefficient l v' d] at f
  rw [dist_zero_right]
  change ‖term (U i) k (b i) (g i) d -
    (volumeRate (W i) (U i):ℂ)*term (W i) k (b i) (g i) d‖ < _ at f
  have b' := (shrink v' j p).trans_lt u
  rw [lt_div_iff₀ (pow_pos a _),norm_sub_rev] at f
  have t := mul_le_mul_of_nonneg_left (norm_sub_norm_le
    ((volumeRate (W i) (U i):ℂ)*term (W i) k (b i) (g i) d)
    (term (U i) k (b i) (g i) d)) (sq_nonneg R)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rate_pos _ _).le] at t
  linarith only [f,b',t,mul_le_mul_of_nonneg_right o.le
    (norm_nonneg (term (W i) k (b i) (g i) d))]

#print axioms shrink
#print axioms Window.higher
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
