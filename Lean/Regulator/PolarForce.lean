import SpatialForce

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

open YMCS.FourierMinimum
variable {τ β : ℝ} {C : Cov M}

lemma current_add (hc : Positive C) (a b : Data M) :
    current C (a+b) = current C a + current C b := by
  funext p i
  simp only [Pi.add_apply,current_apply hc,mul_add,sum_add_distrib]

theorem mixed_pair (hc : Positive C) (a b : Data M) :
    action C (a+b) - action C a - action C b =
    2 * (∑ p, ∑ i, (current C b p i * conj (a p i)).re) := by
  have v := Schur.square hc (a+b) (horizontal hc b)
  have u : Schur.pair (a+b) (current C b) =
      (∑ p, ∑ i, (current C b p i * conj (a p i)).re) + action C b := by
    rw [← Schur.self hc b]
    simp only [Schur.pair,Pi.add_apply,add_mul,Complex.add_re,sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun p _ => sum_congr rfl fun i _ => ?_)
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [current_add hc,add_sub_cancel_right,u] at v
  change action C a = _ at v
  unfold action at *
  linarith

lemma normalized_add (β : ℝ) (u v : Angle M) :
    normalized β (u+v) = normalized β u + normalized β v := by
  funext p i
  simp [normalized,coeff,mul_add,sum_add_distrib,add_div]

def spike (x : Site M) (i : Axis) (a : ℂ) : Angle M :=
  fun y j => if y = x then if j = i then a else 0 else 0

def scale (β : ℝ) (M : Shape) :=
  Real.sqrt (β * Fintype.card (Site M)) / (Fintype.card (Site M):ℝ)

lemma scale_sq (hb : 0 < β) (M : Shape) :
    (scale β M:ℂ)^2 = (β:ℂ)/(Fintype.card (Site M):ℂ) := by
  rw [← Complex.ofReal_pow,scale,div_pow,Real.sq_sqrt (by positivity)]
  have m : (Fintype.card (Site M):ℝ) ≠ 0 := by positivity
  rw [show β * Fintype.card (Site M)/(Fintype.card (Site M):ℝ)^2 =
    β/Fintype.card (Site M) by field_simp]
  push_cast
  rfl

theorem normalized_spike (β : ℝ) (x : Site M) (i : Axis) (a : ℂ) (q : Mode M) (j : Axis) :
    normalized β (spike x i a) q j =
      if j = i then (scale β M:ℂ) * q (-x) * a else 0 := by
  by_cases h : j = i
  · simp [spike,normalized,coeff,scale,h]
    ring
  simp [spike,normalized,coeff,h]
end
end YMCS.Torus.Schur.Window
