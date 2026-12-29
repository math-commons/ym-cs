import SignedFiveTrace
/-! Pass the normalized matrix difference to the original signed Wilson integrals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


def value (β : ℝ) (k : ℤ) (N : Shape) (f : Probe) :=
  expectation β k (fun U : Field N => (f.f (input U) : ℂ))

def adjust (k : ℤ) (z : ℂ) := if k < 0 then conj z else z

lemma poly_limit (p : 0 ≤ β) (k : ℤ) (N : Shape) (f : Probe) :
    Tendsto (fun j => polyRead β k.natAbs j N f) atTop (𝓝 (adjust k (value β k N f))) := by
  have t := (marked_limit p k.natAbs N f).div
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (signed_limit p k N))
    (show ((Z N β k).re:ℂ) ≠ 0 by exact_mod_cast (strict_trace N p k).2.ne')
  rw [adjust,value,expectation]
  rw [(strict_trace N p k).1]
  by_cases g : k < 0
  · rw [if_pos g,map_div₀,Complex.conj_ofReal,← integral_conj]
    have e : (fun U : Field N => conj (density β k U * (f.f (input U) : ℂ))) =
        fun U => density β (k.natAbs:ℤ) U * (f.f (input U) : ℂ) := by
      funext U
      simp only [density,determinant,if_pos g,if_neg (not_lt.mpr (Int.natCast_nonneg k.natAbs)),
        Int.natAbs_natCast,map_mul,map_pow,Complex.conj_ofReal,Complex.star_def,starRingEnd_self_apply]
    rw [e]
    exact t
  rw [if_neg g]
  rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt g)] at t
  exact t

def curvature (β : ℝ) (k : ℤ) (s a b D : ℕ) :=
  |heatZ β k s a b * heatZ β k (s+2*D) a b / (heatZ β k (s+D) a b)^2 - 1|

theorem length_difference (p : 0 ≤ β) (k : ℤ) (a b D : ℕ) {f : Probe} (h : block r 2 f) :
    let t := 2*(r+1)
    ‖value β k (dim (t+D) a b) f - value β k (dim t a b) f‖^2 ≤
      readout β k (dim t a b) (expand r 2 1 f) * curvature β k t a b D := by
  intro t
  have q := (((signed_limit p k (dim t a b)).mul (signed_limit p k (dim (t+2*D) a b))).div
    ((signed_limit p k (dim (t+D) a b)).pow 2)
    (pow_pos (strict_trace _ p k).2 2).ne').sub_const 1
  have d := le_of_tendsto_of_tendsto'
    (((poly_limit p k (dim (t+D) a b) f).sub (poly_limit p k (dim t a b) f)).norm.pow 2)
    ((Complex.continuous_re.continuousAt.tendsto.comp (poly_limit p k (dim t a b) (expand r 2 1 f))).mul q)
    (fun j => poly_variation p k.natAbs j a b D h)
  have w (x y : ℂ) : ‖adjust k x - adjust k y‖ = ‖x-y‖ := by
    unfold adjust
    split
    · rw [← map_sub,Complex.norm_conj]
    rfl
  rw [w] at d
  refine d.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (Complex.abs_re_le_norm _) ?_) (abs_nonneg _)
  unfold adjust
  split
  · rw [Complex.norm_conj]; exact le_rfl
  exact le_rfl

end YMCS.Marked.Shell.LocalPhase
end
