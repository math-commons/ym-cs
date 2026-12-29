import GridPath
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {f : Test M}
    {A T θ : ℝ} {y : Field M → ℝ}

namespace Laws

def geom (W : Laws N) (Y : Laws M) (V : Field M) :=
  √((Y.e V/W.zE)*(Y.p V/W.zP))

lemma geom_nn (W : Laws N) (Y : Laws M) (V : Field M) : 0 ≤ W.geom Y V :=
  sqrt_nonneg _

theorem geom_pair (w : W.positive) (h : Y.good) (V : Field M) :
    Pair (W.geom Y V:ℂ) (Y.e V / W.zE) (Y.p V / W.zP) := by
  have a := div_nonneg (h V).left w.1.le
  have b := div_nonneg (h V).right w.2.le
  exact Pair.make a b (by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,geom,
    Real.sq_sqrt (mul_nonneg a b)])

theorem geom_le (w : W.positive) (h : Y.good) (V : Field M) :
    W.geom Y V ≤ W.mixture Y V :=
  amgm (div_nonneg (h V).left w.1.le) (div_nonneg (h V).right w.2.le)

theorem geom_int (w : W.positive) (h : Y.good) :
    Integrable (W.geom Y) (prior M) := by
  have m := ((Y.ie.div_const W.zE).aestronglyMeasurable.mul
    (Y.ip.div_const W.zP).aestronglyMeasurable)
  refine (W.mixture_integrable Y).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable m)
    (Eventually.of_forall fun V => ?_)
  rw [Real.norm_of_nonneg (geom_nn _ _ _)]
  exact geom_le w h V

end Laws

namespace Test

def product (f : Test M) (W : Laws N) (Y : Laws M) :=
  f.pure Y / W.zE * (f.doubled Y / W.zP)

theorem cauchy (w : W.positive) (h : Y.good) (f : Test M) :
    (∫ V, W.geom Y V * f.w V ∂prior M)^2 ≤ f.product W Y := by
  have j := Pair.variation (fun V => (Laws.geom_pair w h V).scale (f.lo V))
    (show Integrable (fun V => (W.geom Y V:ℂ) * (f.w V:ℂ)) (prior M) by
      simpa using (f.weight (Laws.geom_int w h)).ofReal (𝕜 := ℂ))
    (f.weight (Y.ie.div_const W.zE)) (f.weight (Y.ip.div_const W.zP))
  have k := j.bound
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,abs_of_nonneg (f.lo _),
    abs_of_nonneg (Laws.geom_nn _ _ _),div_mul_eq_mul_div,integral_div] at k
  rw [product,div_mul_eq_mul_div]
  exact k

end Test

end
end YMCS.Torus.Vacuum.Comparison
