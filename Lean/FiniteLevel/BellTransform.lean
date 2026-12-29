import BellChord
/-!
# The centered generating function is controlled by one real second difference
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

def atom (k : ℤ) (β h : ℝ) (U : Torus.Field N) : ℂ :=
  ↑(h * (Torus.energy U - energySum k N β))

def tr (N : Shape) (k : ℤ) (β h : ℝ) :=
  generating k β (atom (N:=N) k β h) 0

def logTr (N : Shape) (k : ℤ) (β h : ℝ) (z : ℂ) := Complex.log (tr N k β h z)

lemma cont (N : Shape) (k : ℤ) (β h : ℝ) :
    Continuous (atom (N:=N) k β h) :=
  Complex.continuous_ofReal.comp (continuous_const.mul
    (energy_continuous.sub continuous_const))

lemma entire (N : Shape) (k : ℤ) (β h : ℝ) :
    Differentiable ℂ (tr N k β h) := entire_at k β (cont N k β h)

lemma rewrite_tr (N : Shape) (k : ℤ) (p : 0 < β) (h : ℝ) (z : ℂ) :
    tr N k β h z = centered N k β (z * h) := by
  rw [tr,Halving.centered,← Mirror.Perturb.division,Mirror.Perturb.ratio,Mirror.Perturb.reading,
    Torus.WilsonLoop.Time.Ribbon.pairing_apply,expectation,real_mean N k p,generating,
    MarkedIntegral.response,div_mul_eq_mul_div,← integral_mul_const]
  refine congrArg (fun x : ℂ => x / Z N β k) (integral_congr_ae (ae_of_all _ fun U => ?_))
  dsimp only
  rw [total_apply,sum_mark,Layer.nil,one_mul,pow_zero,mul_one,mul_assoc,
    ← Complex.exp_add,atom,Complex.ofReal_mul,Complex.ofReal_sub]
  congr 2
  ring

lemma real_tr (N : Shape) (k : ℤ) (p : 0 < β) (e : 0 ≤ β-t*h) :
    tr N k β h t = ↑(exp (excess N k β (β-t*h))) := by
  have a := strict_trace N p.le k
  have b := strict_trace N e k
  rw [rewrite_tr N k p,Halving.centered,real_mean N k p,← Complex.ofReal_mul,← Complex.ofReal_sub,
    real_axis,b.1,a.1,← Complex.ofReal_div,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ← Complex.ofReal_exp,← Complex.ofReal_mul]
  rw [excess,value,value,negative,exp_sub,exp_sub,exp_log b.2,exp_log a.2]
  rw [div_eq_mul_inv _ (exp _),← Real.exp_neg]
  congr 3
  ring

lemma at_zero (N : Shape) (k : ℤ) (p : 0 < β) (h : ℝ) : tr N k β h 0 = 1 := by
  simpa [excess] using real_tr N k p (h:=h) (t:=0) (by simpa using p.le)

lemma log_real (N : Shape) (k : ℤ) (p : 0 < β) (e : 0 ≤ β-t*h) :
    logTr N k β h t = ↑(excess N k β (β-t*h)) := by
  rw [logTr,real_tr N k p e,← Complex.ofReal_log (exp_pos _).le,Real.log_exp]

lemma vertical (u : EvenBox N) (k : ℤ) (p : 0 < β) (h : ℝ) (z : ℂ) :
    ‖tr N k β h z‖ ≤ ‖tr N k β h z.re‖ := by
  rw [rewrite_tr N k p,rewrite_tr N k p,Halving.centered,Halving.centered,real_mean N k p,
    norm_mul,norm_mul,norm_div,norm_div,Complex.norm_exp,Complex.norm_exp,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,real_axis]
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_mul,sub_zero]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (norm_nonneg (Z N β k))) (exp_pos _).le
  simpa using Facet.partition u k ((β:ℂ)-z*h)

#print axioms cont
#print axioms entire
#print axioms rewrite_tr
#print axioms real_tr
#print axioms at_zero
#print axioms log_real
#print axioms vertical
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
