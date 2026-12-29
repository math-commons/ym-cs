import SignedFiveLiftPath
/-! Local dependence of the prediction at all points of a walk ball. -/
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

lemma Alike.grow (h : Alike x r U V) (a : d ≤ r) : Alike x d U V :=
  fun y g => h y (g.grow a)

lemma Alike.move (h : Alike x (r+d) U V) (a : WalkBall x r y) : Alike y d U V :=
  fun z g => h z (a.join g)

lemma Alike.leg (h : Alike x (r+1) U V) (a : Dir) :
    (links U).U x a = (links V).U x a := by
  rcases a with ⟨i,b⟩
  cases b
  · exact h x (here _ _) i
  have e : WalkBall x (r+1) (x-Pi.single i 1) := by
    simpa [links,sub_eq_add_neg] using (here x r).next (i,true)
  exact congrArg Inv.inv (h _ e i)

lemma Alike.along (h : Alike x r U V) (p : List Dir) (b : p.length ≤ r) :
    (links U).along x p = (links V).along x p := by
  induction p generalizing x r with
  | nil => rfl
  | cons a p ih =>
    have t := h.grow (show p.length+1 ≤ r from b)
    rw [Links.along,Links.along,t.leg]
    rw [add_comm] at t
    exact congrArg (_ * ·) (ih (t.move ((here x 0).next a)) le_rfl)

lemma Alike.predict {U V : Field (Cells.fine o M)} {x : Site M}
    (h : Alike (Cells.start o x) (reach o) U V) (i : Axis) :
    Vacuum.predict o M U (x,i) = Vacuum.predict o M V (x,i) := by
  have y (a : Cells.Seeds o) : (staple o i a).length ≤ reach o := by
    have := YMCS.MeanSeries.walk_length o a
    simp [staple,YMCS.TreeQuotient.segment,rev,reach]
    omega
  have f (a : Cells.Seeds o) := h.along _ (y a)
  have g := h.along (segment i o.val) (by simp [YMCS.TreeQuotient.segment,reach]; omega)
  apply Subtype.ext
  change Cells.predict o M U x i = Cells.predict o M V x i
  unfold staple at f
  simp only [Cells.predict,Prediction.prediction,f,g]


def distanceIn (o : ℕ+) (r : ℕ) := r*o.val + reachFace o

lemma Alike.forecast {U V : Field (Cells.fine o M)} {x : Site M}
    (h : Alike (Cells.start o x) (distanceIn o r) U V) (W : Field M) :
    Alike x r (W * Vacuum.predict o M U) (W * Vacuum.predict o M V) := by
  intro y e i
  have a := (h.move (e.lift o)).grow (show reach o ≤ reachFace o from Nat.le_add_left _ _)
  exact congrArg (W (y,i) * ·) (a.predict i)

end YMCS.Marked.Shell.LocalPhase
end
