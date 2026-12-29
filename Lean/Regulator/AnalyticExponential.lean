import AnalyticTower
import Mathlib.Analysis.SpecialFunctions.Exponential

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Matrix.Norms.Operator
namespace YMCS.Torus.Vacuum.Colour
open NormedSpace Prediction Germ
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

def generator : Triple →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap
    { toFun := lie
      map_add' := plus
      map_smul' := times }

def takeEntry (i j : Color) : Block →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => m i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem analytic_move {a : E → Triple} (ha : ContDiffAt ℝ ω a x) :
    LinkAt (fun z => move (a z)) x := by
  have h := generator.contDiff.contDiffAt.comp x ha
  have e : ContDiffAt ℝ ω exp (generator (a x)) :=
    (exp_analytic (𝕂 := ℝ) _).contDiffAt
  intro i j
  exact (takeEntry i j).contDiff.contDiffAt.comp x (e.comp x h)

lemma move_zero : move 0 = 1 := by
  apply Subtype.ext
  change exp (generator 0) = (1:Block)
  rw [map_zero,exp_zero]

theorem move_jet (v : Triple) : Jet (fun t : ℝ => (move (t • v)).val) (lie v) := by
  refine ⟨by simp [move_zero],?_⟩
  have d : HasDerivAt (fun t : ℝ => exp (t • lie v)) (lie v) 0 := by
    simpa using! hasDerivAt_exp_smul_const (lie v) (0:ℝ)
  intro i j
  simp only [move,times]
  exact (takeEntry i j).hasFDerivAt.comp_hasDerivAt 0 d

theorem angle_field {M : Shape} {a : E → Space M} (ha : ContDiffAt ℝ ω a x) :
    FieldAt (fun z => MeanSeries.linksOf (a z)) x := by
  intro e
  exact analytic_move (a := fun z => WithLp.toLp 2 (a z e))
    ((contDiffAt_piLp 2).mpr fun i => contDiffAt_pi.mp (contDiffAt_pi.mp ha e) i)

lemma links_zero {M : Shape} : MeanSeries.linksOf (0:Space M) = 1 :=
  funext fun _ => move_zero

end
end YMCS.Torus.Vacuum.Colour
