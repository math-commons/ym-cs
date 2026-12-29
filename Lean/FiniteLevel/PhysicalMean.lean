import PhysicalEnergy
/-!
# Reality of the intensive mean and insensitivity to the physical shape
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

theorem real_mean (N : Shape) (k : ℤ) (q : 0 < β) :
    Halving.moment N k β = ↑(energySum k N β) := by
  have a := Halving.tangent N k q.le
  rw [← Complex.ofReal_zero] at a
  have h : HasDerivAt (fun x : ℝ => Real.log (Z N (β-x) k).re - Real.log (Z N β k).re)
      (energySum k N β) 0 := by
    have t := ((hasDerivAt_id' (0:ℝ)).const_sub β)
    have r := (Flow.derivative N k (show 0 ≤ β-0 by linarith)).comp (0:ℝ) t
    simpa only [sub_zero,neg_mul_neg,mul_one,Function.comp_def] using
      r.sub_const (Real.log (Z N β k).re)
  apply a.comp_ofReal.unique
  apply h.ofReal_comp.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds q] with x e
  exact real_change N k q.le (sub_nonneg.mpr e.le)

def intensiveMean (N : Shape) (k : ℤ) (β : ℝ) := β / V N * energySum k N β

lemma first_eq (N : Shape) (k : ℤ) (q : 0 < β) (c : ℝ) :
    96 * exp c * (indexAt N k β c 1).re = intensiveMean N k β := by
  rw [linear _ _ q.le,real_mean _ _ q,← Complex.ofReal_mul,Complex.ofReal_re,Halving.widthAt,
    intensiveMean,V]
  have a := exp_pos c
  field_simp

theorem Family.mean_difference (q : Family lmt W b L) (w : Family lmt U b H) (k : ℤ) :
    Tendsto (fun i => intensiveMean (W i) k (b i) - intensiveMean (U i) k (b i))
      lmt (𝓝 0) := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  have g := (Complex.continuous_re.continuousAt.tendsto.comp (q.difference w p k 0)).const_mul (96 * exp (Mirror.fee k D))
  simp only [Function.comp_def,pow_zero,one_mul,Complex.zero_re,mul_zero,Complex.sub_re,mul_sub] at g
  refine g.congr' ?_
  filter_upwards [q.good] with i y
  rw [first_eq _ _ y.2.pos,first_eq _ _ y.2.pos]

#print axioms real_mean
#print axioms first_eq
#print axioms Family.mean_difference

end Physical

end YMCS.Marked.FiniteLevel.Flow
