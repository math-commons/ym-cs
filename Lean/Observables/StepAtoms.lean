import StepJets

/-!
# Link coordinates, face projections and entries of a face difference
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


inductive Sensor (M : Shape)
  | link (x : Site M) (i a : Axis)
  | face (x : Site M) (i j a : Axis)
  | delta (x : Site M) (i j : Axis) (a b : Color) (u : Axis)

def Sensor.base : Sensor M → Site M
  | .link x .. | .face x .. | .delta x .. => x

def Sensor.closed : Sensor M → Prop
  | .link .. => False
  | _ => True

def Sensor.read (p : Setup l τ k) : Sensor M → Field M → ℂ
  | .link x i a => angleEntry (selectAngles p) a x i
  | .face x i j a => faceRead p x i j a
  | .delta x i j a b u => faceDelta i j a b x u

def Sensor.linear (p : Setup l τ k) (v : AngleSlot M → ℝ) : Sensor M → ℂ
  | .link x i a => (v ((x,i),a) : ℂ)
  | .face x i j a => component p.t a (loopJet p v x i j)
  | .delta x i j a b u =>
    loopJet p v (x + Prediction.d _ u) i j a b - loopJet p v x i j a b

theorem Sensor.jet (s : SingleChart p.t) (b : A 0 = 0) (h : HasDerivAt A v 0)
    (u : Sensor M) :
    HasDerivAt (fun t => u.read p (expPoint p.t (A t))) (u.linear p v) 0 := by
  cases u with
  | link x i a => exact angle_along s b h x i a
  | face x i j a => exact read_jet (loop_along p b h x i j) _ _
  | delta x i j a c r =>
    exact ((loop_along p b h (x + Prediction.d _ r) i j).2 a c).sub
      ((loop_along p b h x i j).2 a c)

lemma Sensor.flat (p : Setup l τ k) {u : Sensor M} (h : u.closed) : ZeroIfFlat (u.read p) := by
  cases u with
  | link => exact False.elim h
  | face x i j a => exact face_flat p x i j a
  | delta x i j a b r =>
    intro U h
    simp only [read,faceDelta,h _ _ _,sub_self]

lemma Sensor.identity (s : SingleChart p.t) (u : Sensor M) :
    u.read p 1 = 0 := by
  have a : selectAngles p (1 : Field M) = 0 := by
    rw [← Continuation.exp_zero p.t]
    exact select_on s _ (by rw [norm_zero];exact p.room.live.le)
  cases u with
  | link => simp [read,angleEntry,a]
  | face x i j a => exact face_flat p x i j a _ (LocalLift.flat (frame_self _))
  | delta x i j a b r =>
    exact Sensor.flat p (u:=.delta x i j a b r) trivial _ (LocalLift.flat (frame_self _))

#print axioms Sensor.jet
#print axioms Sensor.flat
#print axioms Sensor.identity

end YMCS.Marked.XJ.Match.Compatible.LocalLift
