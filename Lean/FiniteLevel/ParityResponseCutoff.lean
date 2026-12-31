import ParityResponseCost
/-!
# Simultaneous conditioning estimate for a full response
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple Curvature.Jet.Response Curvature.Block.Matching
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] {r : ℝ}
variable {f g : (ι → E) → ℝ} {A B : ℝ}

structure ResponseBound {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    (u : ResponseFields (ι → E)) (H X Y XY HX HY HXY : ℝ) : Prop where
  h : Growth u.H H 1
  x : Growth u.X X 1
  y : Growth u.Y Y 1
  xy : Growth u.XY XY 1
  hx : Growth u.HX HX 1
  hy : Growth u.HY HY 1
  hxy : Growth u.HXY HXY 1

variable {u : ResponseFields (ι → E)} {H X Y XY HX HY HXY : ℝ}

def responseCost (e d H X Y XY HX HY HXY : ℝ) :=
  e * (24*(H*X*Y)*d^3 + 4*(H*XY + X*HY + Y*HX)*d^2 + HXY*d)

theorem ResponseBound.release (a : ResponseBound u H X Y XY HX HY HXY)
    (hr : 0 < r) (small : radiusLoss E (Fintype.card ι) r ≤ 1) :
    |u.read (product volume r) - u.read (full ι E)| ≤
      responseCost (radiusLoss E (Fintype.card ι) r) ((Fintype.card ι:ℝ)*base E)
        H X Y XY HX HY HXY := by
  have t := a.h.truncate a.x a.y hr small
  have b := a.h.cov_error a.xy hr small
  have c := a.x.cov_error a.hy hr small
  have d := a.y.cov_error a.hx hr small
  have e := a.hxy.mean_error hr small
  have combine {x y p q i j : ℝ} (h : |x-y| ≤ i) (k : |p-q| ≤ j) :
      |x+p-(y+q)| ≤ i+j := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h k)
  exact (combine (combine (combine (combine t b) c) d) e).trans_eq (by
    unfold responseCost; ring)

#print axioms ResponseBound.release
end YMCS.Conditioned
end
