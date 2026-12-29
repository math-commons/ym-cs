import SeamEstimate
/-!
# Uniform vanishing against all equal-time bounded spatial insertions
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
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}

lemma period_limit (q : Family lmt W b L) (i : Axis) :
    Tendsto (fun j => ((W j i).val:ℝ)) lmt atTop := by
  apply tendsto_atTop_mono' _ _ (q.escapes.const_mul_atTop
    (div_pos (q.live i) (by norm_num : (0:ℝ)<8)))
  filter_upwards [q.good,(q.spans i).eventually (le_mem_nhds (half_lt_self (q.live i)))]
    with j y u
  have f := y.2.pos
  field_simp at u
  linarith only [u]

lemma variance_eq (N : Shape) (β : ℝ) (k : ℤ) :
    variance N β k = (expectation (N:=N) β k (fun U => source k β U ^ 2)).re := by
  rw [variance,plain]
  simp only [ContinuousMap.mul_apply,Complex.ofReal_mul,sq]
  rfl

lemma variance_limit (q : Family lmt W b L) (k : ℤ) :
    Tendsto (fun j => variance (W j) (b j) k) lmt (𝓝 0) := by
  simp only [variance_eq]
  simpa only [Function.comp_def,Complex.zero_re] using
    Complex.continuous_re.continuousAt.tendsto.comp (q.powers k (by decide : 0 < 2))

lemma uniform (q : Family lmt W b L) (k : ℤ) (i : Axis) (e : 0 < δ) :
    ∀ᶠ j in lmt, ∀ F : Layer (W j) i,
      ‖probe (b j) k (spatial F) (total (W j) (b j) k)‖ < δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  let r := 1 / δ
  have z : 0 < r := by unfold r; positivity
  have a := ((variance_limit q k).const_mul (4*r^2)).add_const 1
  have y := a.add ((tendsto_const_nhds (x:=4 * price r (edgeCost (Mirror.fee k D)))).div_atTop
    (period_limit q i))
  rw [mul_zero,zero_add,add_zero] at y
  filter_upwards [q.prepaid,y.eventually_lt_const (by norm_num : (1:ℝ) < 4)] with j u g F
  have w := (spatial_bound u p k z.le F).trans_lt g
  have h : 4*r*δ = 4 := by unfold r; field_simp
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < 4*r)).mp (w.trans_eq h.symm)

theorem decouple (q : Family lmt W b L) (k : ℤ) (F : ∀ j, Layer (W j) i) :
    Tendsto (fun j => expectation (b j) k
      (fun U => (F j).fn U * source k (b j) U)) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ e => ?_
  filter_upwards [uniform q k i e] with j u
  rw [dist_zero_right]
  exact u (F j)

#print axioms period_limit
#print axioms variance_eq
#print axioms variance_limit
#print axioms uniform
#print axioms decouple

end Seam

end YMCS.Marked.FiniteLevel.Flow
