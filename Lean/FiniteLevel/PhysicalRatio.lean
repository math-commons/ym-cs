import PhysicalMix
/-!
# Normalized cumulant differences at arbitrary rectangular shapes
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

lemma divide {a b : ℝ} (x y : ℂ) (p : 0 < a) (q : 0 < b) (d : ℕ) :
    ((b:ℂ)*a^(d+1)*x - a*b^(d+1)*y)/(b*a^(d+1):ℂ) = x - (↑(b/a):ℂ)^d*y := by
  have t := Complex.ofReal_ne_zero.mpr p.ne'
  have u := Complex.ofReal_ne_zero.mpr q.ne'
  rw [Complex.ofReal_div,div_pow,pow_succ,pow_succ]
  field_simp

def volumeRate (N M : Shape) := fraction M N / fraction N M

lemma Family.rate_limit (q : Family lmt W b L) (w : Family lmt U b H) :
    Tendsto (fun i => volumeRate (W i) (U i)) lmt (𝓝 (amount H / amount L)) := by
  have a := amount_pos q.live
  have e := amount_pos w.live
  have v := (w.portion q).div (q.portion w) (div_pos a (add_pos a e)).ne'
  rw [add_comm (amount H),div_div_div_cancel_right₀ (add_pos a e).ne'] at v
  exact v

theorem Family.difference (q : Family lmt W b L) (w : Family lmt U b H) (p : Prices 1 D)
    (k : ℤ) (d : ℕ) :
    Tendsto (fun i =>
      indexAt (W i) k (b i) (Mirror.fee k D) (d+1) -
        (volumeRate (W i) (U i):ℂ)^d * indexAt (U i) k (b i) (Mirror.fee k D) (d+1))
      lmt (𝓝 0) := by
  have a := amount_pos q.live
  have v := amount_pos w.live
  have y := ((w.portion q).ofReal.mul ((q.portion w).ofReal.pow (d+1)))
  have e := ((q.vanish w p k).limit (d+1)).div y (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_pos v (add_pos v a)).ne')
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (div_pos a (add_pos a v)).ne')))
  rw [zero_div] at e
  refine e.congr' ?_
  filter_upwards [q.prepaid,w.prepaid] with i f g
  simp only [Pi.div_apply,index_eq f g p]
  exact divide _ _ (frac_pos _ _) (frac_pos _ _) _

#print axioms divide
#print axioms Family.rate_limit
#print axioms Family.difference

end Physical

end YMCS.Marked.FiniteLevel.Flow
