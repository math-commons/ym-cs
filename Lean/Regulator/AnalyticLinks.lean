import VacuumSpectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate
namespace YMCS.Torus.Vacuum.Germ
open Prediction LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

def LinkAt (U : E → SU) (x : E) : Prop :=
  ∀ i j, ContDiffAt ℝ ω (fun y => (U y).val i j) x

def FieldAt (U : E → Field M) (x : E) : Prop :=
  ∀ e, LinkAt (fun y => U y e) x

/-- The regularity of the action is imposed in the independent
quaternion coordinates on the actual compact configuration space. -/
def Regular (A : Field M → ℝ) := ContDiffAt ℝ ω (A ∘ lift) 0

lemma real {u : E → ℂ} (h : ContDiffAt ℝ ω u x) :
    ContDiffAt ℝ ω (fun y => (u y).re) x :=
  Complex.reCLM.contDiff.contDiffAt.comp x h

lemma imag {u : E → ℂ} (h : ContDiffAt ℝ ω u x) :
    ContDiffAt ℝ ω (fun y => (u y).im) x :=
  Complex.imCLM.contDiff.contDiffAt.comp x h

lemma cx {u : E → ℝ} (h : ContDiffAt ℝ ω u x) :
    ContDiffAt ℝ ω (fun y => (u y:ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h

lemma LinkAt.mul {U V : E → SU} (h : LinkAt U x) (k : LinkAt V x) :
    LinkAt (fun y => U y * V y) x := by
  intro i j
  change ContDiffAt ℝ ω (fun y => ((U y).val * (V y).val) i j) x
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ => (h i r).mul (k r j)

lemma LinkAt.rev {U : E → SU} (h : LinkAt U x) :
    LinkAt (fun y => (U y)⁻¹) x := by
  intro i j
  exact Complex.conjCLE.contDiff.contDiffAt.comp x (h j i)

lemma LinkAt.loss {U : E → SU} (h : LinkAt U x) :
    ContDiffAt ℝ ω (fun y => defect (U y)) x := by
  simp only [defect,trace_fin_two]
  exact contDiffAt_const.sub ((real ((h 0 0).add (h 1 1))).div_const _)

lemma FieldAt.plaq {U : E → Field M} (h : FieldAt U x) (y : Site M) (i j : Axis) :
    LinkAt (fun a => face (U a) y i j) x :=
  (((h (y,i)).mul (h (step y i,j))).mul (h (step y j,i)).rev).mul (h (y,j)).rev

theorem FieldAt.action {U : E → Field M} (h : FieldAt U x) :
    ContDiffAt ℝ ω (fun a => energy (U a)) x :=
  ContDiffAt.sum fun y _ => ContDiffAt.sum fun i _ => (h.plaq y (i+1) (i+2)).loss

lemma FieldAt.path {U : E → Field M} (h : FieldAt U x) (y : Site M) (w : List Dir) :
    LinkAt (fun a => (links (U a)).along y w) x := by
  induction w generalizing y with
  | nil => exact fun _ _ => contDiffAt_const
  | cons d w ih =>
    have r : LinkAt (fun a => (links (U a)).U y d) x := by
      simp only [links]
      split_ifs
      · exact (h _).rev
      · exact h _
    exact r.mul (ih (y + (links (1 : Field M)).shift d))

end
end YMCS.Torus.Vacuum.Germ
