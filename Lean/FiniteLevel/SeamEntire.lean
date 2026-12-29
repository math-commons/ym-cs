import SeamGrowth
/-!
# Locally uniform complex bounds for the centered mixed transform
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

lemma produced (A : List (Layer N i)) (β : ℝ) (k : ℤ) (z : ℂ) :
    mixed β k (witness A) 0 z =
      functional β k A (Mirror.Perturb.total univ (z * ↑(β / V N))) *
        Complex.exp (-(z * ↑(intensiveMean N k β))) := by
  rw [mixed_value,functional_apply,expectation,expectation,div_mul_eq_mul_div,← integral_mul_const]
  refine congrArg (fun x : ℂ => x / Z N β k) (integral_congr_ae (ae_of_all _ fun U => ?_))
  dsimp only [witness,ContinuousMap.coe_mk]
  rw [Mirror.Perturb.total_apply,sum_mark,mul_assoc,mul_assoc,← Complex.exp_add,
    Physical.source,centeredEnergy,intensiveMean,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_mul]
  congr 3
  ring

lemma intensive_bound (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Mirror.Funded N β k D c) :
    |intensiveMean N k β| ≤ 6*exp c := by
  have h := div_pos (by linarith : 0 < β) (Vpos N)
  rw [intensiveMean,abs_mul,abs_of_pos h]
  exact (mul_le_mul_of_nonneg_left (rate_bound d p b w) h.le).trans_eq
    (rate_scale N c (by linarith))

theorem entire_bound (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Mirror.Funded N β k D c) (hr : 0 < r) (a : 2*r ≤ V N) (h : ‖z‖ ≤ r)
    (A : List (Layer N i)) :
    ‖mixed β k (witness A) 0 z‖ ≤ exp (30*r*exp c) := by
  rw [produced,norm_mul,Complex.norm_exp]
  have q := (Complex.re_le_norm (-(z * ↑(intensiveMean N k β))))
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs] at q
  have y := q.trans (mul_le_mul h (intensive_bound d b p w) (abs_nonneg _) hr.le)
  refine (mul_le_mul (volume_cost d b p w hr a h A) (Real.exp_le_exp.mpr y)
    (exp_pos _).le (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma singleton_eq (F : Layer N i) : spatial F = witness [F] := by ext U; simp [spatial,witness]

lemma spatial_cost (u : Halving.ready N β) (p : Prices 1 D) (k : ℤ)
    (hr : 0 < r) (a : 2*r ≤ V N) (h : ‖z‖ ≤ r) (F : Layer N i) :
    ‖mixed β k (spatial F) 0 z‖ ≤ exp (30*r*exp (Mirror.fee k D)) := by
  rw [singleton_eq]
  exact entire_bound u.1 u.2.1 p (Mirror.fund p k u.2.2) hr a h _

#print axioms produced
#print axioms intensive_bound
#print axioms entire_bound
#print axioms spatial_cost

end Seam

end YMCS.Marked.FiniteLevel.Flow
