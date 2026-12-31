import ParityResponseDifference
import ParityResponseCutoff
import ParityResponseRead
/-!
# All fourteen moments for the standard high law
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

theorem ResponseBound.finite {u : ResponseFields (ι → E)} {H X Y XY HX HY HXY : ℝ}
    (d : ResponseBound u H X Y XY HX HY HXY) :
    u.Moments (full ι E) :=
  ⟨d.h.integrable,d.x.integrable,d.y.integrable,d.xy.integrable,d.hx.integrable,
    d.hy.integrable,d.hxy.integrable,(d.h.mul d.x).integrable,(d.h.mul d.y).integrable,
    (d.x.mul d.y).integrable,(d.h.mul (d.x.mul d.y)).integrable,(d.h.mul d.xy).integrable,
    (d.x.mul d.hy).integrable,(d.y.mul d.hx).integrable⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => PiLp 2 (fun _ : ι => E)

theorem fields_finite (u : ResponseState F) (L : V →L[ℝ] F) :
    (u.fields (fun X => L (WithLp.toLp 2 X))).Moments (full ι E) := by
  have k {a : F → ℝ} (p : Poly a) :
      Integrable (fun X => a (L (WithLp.toLp 2 X))) (full ι E) :=
    full_integrable (p.pull L)
  exact ⟨k u.h,k u.x,k u.y,k u.xy,k u.hx,k u.hy,k u.hxy,
    k (u.h.mul u.x),k (u.h.mul u.y),k (u.x.mul u.y),k (u.h.mul (u.x.mul u.y)),
    k (u.h.mul u.xy),k (u.x.mul u.hy),k (u.y.mul u.hx)⟩

#print axioms ResponseBound.finite
#print axioms fields_finite
end YMCS.Conditioned
end
