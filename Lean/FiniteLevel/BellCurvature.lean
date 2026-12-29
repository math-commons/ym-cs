import BellPositive
/-!
# Continuity of the physical signed curvature and a point of extensive heat capacity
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

lemma real_integral_cont (N : Shape) (k : ℤ) {A : Torus.Field N → ℂ} (a : Continuous A) :
    Continuous (fun t : ℝ => ∫ U, density t k U * A U ∂prior N) := by
  let W := fun U => density (N:=N) 0 k U * A U
  have d : Differentiable ℂ (MarkedIntegral.response (prior N) W heatSource) :=
    fun z => (MarkedIntegral.derivative (MarkedIntegral.times (density_integrable 0 k)
      (Facet.bounded a)) (source_bounded N) z).differentiableAt
  refine (d.continuous.comp Complex.continuous_ofReal).congr fun t => ?_
  simp only [Function.comp_apply,MarkedIntegral.response,W]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [mul_right_comm,tilt_identity]

lemma curvature_cont (N : Shape) (k : ℤ) (b : 0 < β) :
    ContinuousAt (fluctuation N k) β := by
  have p : ContinuousAt (fun t => Torus.Z N t k) β := by
    simpa [Torus.Z] using (real_integral_cont N k
      (continuous_const (y:=(1:ℂ)))).continuousAt (x:=β)
  have y : ContinuousAt (second N k) β :=
    Complex.continuous_re.continuousAt.comp (((real_integral_cont N k
      ((Complex.continuous_ofReal.comp energy_continuous).pow 2)).continuousAt).div p
      (Facet.zne N b.le k))
  have e : ContinuousAt (energySum k N) β := by
    have h := (slope_derivative N k b).continuousAt.neg
    rw [show -(Stencil.slope N k) = energySum k N by funext t; rw [Pi.neg_apply,negative,neg_neg]] at h
    exact h
  exact y.sub (e.pow 2)

theorem point (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 2 ≤ V N)
    (h : ready N (β*spanFactor k D)) :
    ∃ t ∈ Set.Ioo β (β*spanFactor k D),
      V N ≤ fluctuation N k t * β^2 * ((spanFactor k D-1) * (2*jumpFactor k D)) := by
  have b : 0 < β := by linarith only [u.2.1]
  have z := lt_mul_of_one_lt_right b (span_large p k)
  obtain ⟨t,j,y⟩ := exists_hasDerivAt_eq_slope (Stencil.slope N k) (fluctuation N k) z
    (fun x e => (slope_derivative N k (b.trans_le e.1)).continuousAt.continuousWithinAt)
    (fun x e => slope_derivative N k (b.trans e.1))
  refine ⟨t,j,(force_rise u p k v h).trans_eq ?_⟩
  rw [← (eq_div_iff (sub_pos.mpr z).ne').mp y]
  ring

#print axioms real_integral_cont
#print axioms curvature_cont
#print axioms point
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
