import ParityReentryCenter
import ParityResponseFields
/-!
# Leading Schur response at a retained background

All cumulants at the origin have already been assigned to the
previous increment or removed by centering the input.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Ω : Type} (K : Stage E F) (a : ℝ)

def Stage.atInput (h f g : E → ℝ) (R : Ω → F) : ResponseFields Ω where
  H y := K.mean h (R y) - K.mean h 0
  X y := a * (K.mean f (R y) - K.mean f 0)
  Y y := a * (K.mean g (R y) - K.mean g 0)
  XY y := a^2 * (K.pair f g (R y) - K.pair f g 0)
  HX y := a * (K.pair h f (R y) - K.pair h f 0)
  HY y := a * (K.pair h g (R y) - K.pair h g 0)
  HXY y := a^2 * (K.triple h f g (R y) - K.triple h f g 0)

namespace ResponseState
variable {h f g : E → ℝ}

theorem from_start (c : Poly h) (p : Poly f) (q : Poly g) (R : Ω → F) :
    (((start c p q).advance K).physical a).fields R = K.atInput a h f g R := by
  have d : ∀ u : F, (start c p q).raw K u = K.triple h f g u :=
    fun u => start_response c p q _
  simp only [fields,physical,recenter,normalized,advance,connected,increment,d]
  simp only [start,
    Stage.atInput,Function.comp_def,Stage.mean,Average.const,zero_add]
  congr 1 <;> funext y <;> ring

#print axioms from_start
end ResponseState
end YMCS.Curvature.Block.Matching
end
