import StepFinal

/-!
# Computing the differential on arbitrary differentiable angle curves
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

open YMCS.Torus.Prediction
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation
variable {v : AngleSlot M → ℝ} {A : ℝ → AngleSlot M → ℝ}


lemma ray_at (v : AngleSlot M → ℝ) :
    HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa using (hasDerivAt_id (0:ℝ)).smul_const v

lemma link_along (p : Setup l τ k) (b : A 0 = 0) (h : HasDerivAt A v 0)
    (e : Site M × Axis) :
    Prediction.Jet (fun t : ℝ => (expPoint p.t (A t) e).val) (tangentAt p v e) := by
  refine ⟨by simp [b,Continuation.exp_zero],?_⟩
  intro i j
  have r := ((Continuation.exp_at p.t (0 : AngleSlot M → ℝ) e i j).differentiableAt
    (by simp)).hasFDerivAt
  have atZero {g : (AngleSlot M → ℝ) → ℂ} {D : (AngleSlot M → ℝ) →L[ℝ] ℂ}
      (y : HasFDerivAt g D 0) {W : ℝ → AngleSlot M → ℝ}
      (z : W 0 = 0) (u : HasDerivAt W v 0) : HasDerivAt (fun t => g (W t)) (D v) 0 :=
    (show HasFDerivAt g D (W 0) from by rw [z];exact y).comp_hasDerivAt _ u
  have f := atZero r (by simp) (ray_at v)
  have c := f.unique ((link_jet p v e).2 i j)
  rw [← c]
  exact atZero r b h

def loopJet (p : Setup l τ k) (v : AngleSlot M → ℝ) (x : Site M) (i j : Axis) :=
  tangentAt p v (x,i) + tangentAt p v (Torus.step x i,j) +
    -tangentAt p v (Torus.step x j,i) + -tangentAt p v (x,j)

lemma loop_along (p : Setup l τ k) (b : A 0 = 0) (h : HasDerivAt A v 0)
    (x : Site M) (i j : Axis) :
    Prediction.Jet (fun t : ℝ => (Torus.face (expPoint p.t (A t)) x i j).val)
      (loopJet p v x i j) := by
  let r := link_along p b h
  exact Prediction.prod (Prediction.prod (Prediction.prod
    (r (x,i)) (r (Torus.step x i,j))) (Prediction.inverse (r (Torus.step x j,i))))
    (Prediction.inverse (r (x,j)))

lemma angle_along (s : SingleChart p.t) (b : A 0 = 0) (h : HasDerivAt A v 0)
    (x : Site M) (i a : Axis) :
    HasDerivAt (fun t : ℝ => angleEntry (selectAngles p) a x i (expPoint p.t (A t)))
      (v ((x,i),a) : ℂ) 0 := by
  have g : HasDerivAt (fun t => (A t ((x,i),a):ℂ)) (v ((x,i),a) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.mp h _)
  apply g.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.norm.eventually (ge_mem_nhds
    (show ‖A 0‖ < p.c by rw [b,norm_zero];exact p.room.live))] with t u
  rw [angleEntry,select_on s _ u]

#print axioms ray_at
#print axioms link_along
#print axioms loop_along
#print axioms angle_along

end YMCS.Marked.XJ.Match.Compatible.LocalLift
