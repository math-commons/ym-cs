import SignedFiveMild
import SignedFiveAffectedBall
/-! The common clipped noise carries calmness up a whole coarse walk ball. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

lemma Calm.output {U : Field (Cells.fine o M)} (h : Calm U (Cells.start o i)
    (distanceIn o r) (portion o*t)) (b : 0 ≤ t) (a : quiet W (portion o*t)) :
    Calm (W * Vacuum.predict o M U) i r t := by
  intro w e p q
  have y : WalkBall i r ((links (1:Field M)).endAt i w) := ⟨w,e.le,rfl⟩
  exact (one_face (low_of_quiet a U) (mul_nonneg (portion_pos o).le b) _
    ((y.lift o).calm h) p q).trans_eq (allocated o b)

def liftTest (o : ℕ+) (W : Field M) (g : Comparison.Test M) : Comparison.Test (Cells.fine o M) where
  w U := g.w (W * Vacuum.predict o M U)
  meas := g.meas.comp (measurable_const.mul (meas_predict o M))
  lo _ := g.lo _
  hi _ := g.hi _

lemma Sensitive.pull (a : Sensitive i r g) (o : ℕ+) (W : Field M) :
    Sensitive (Cells.start o i) (distanceIn o r) (liftTest o W g) :=
  fun _ _ h => a _ _ (h.forecast W)

lemma Harmless.pull (a : Harmless i r t g) (l : Sensitive i r g) (b : 0 ≤ t)
    (h : i ∉ touched r W (portion o*t)) :
    Harmless (Cells.start o i) (distanceIn o r) (portion o*t) (liftTest o W g) := by
  intro U m
  have e : Alike i r (clipField W (portion o*t) * Vacuum.predict o M U)
      (W * Vacuum.predict o M U) := fun y f j =>
    congrArg (· * Vacuum.predict o M U (y,j)) (untouched h y f j)
  exact (l _ _ e).symm.trans (a _ (m.output b (clip_quiet W (mul_nonneg (portion_pos o).le b))))

end YMCS.Marked.Shell.LocalPhase
end
