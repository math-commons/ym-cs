import DirectSystem

/-!
# The true single-step error has no constant or linear term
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
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}
variable {r : Coefficients (subGrid l N i)}


def stepError (p : Setup l τ k) (B : Moves l N) (i : ℕ) (o : Sensor (subGrid l N (i+1)))
    (r : Coefficients (subGrid l N i)) (U : Field (subGrid l N i)) :=
  o.factor l • o.read p (view p (B i) U) - r.read p U

def errorFee (p : Setup l τ k) (H : ℝ) := ((Real.sqrt l.val)^5 + H) * unitFee p

lemma error_pos (p : Setup l τ k) (h : 0 ≤ H) : 0 ≤ errorFee p H :=
  mul_nonneg (by positivity) (unitFee_pos p).le

lemma TransferRow.input (v : TransferRow p B i o H r) (s : SingleChart p.t)
    (n : Narrow l p.t) (w : Steps p V B q d) (t : i < d) :
    LocalRead p (priorSite l N i o.base) (errorFee p H) (stepError p B i o r) := by
  have a := (w.step i t).pull w.bound prior_distance (o.cost s n)
  have m := a.mul (o.factor l)
  rw [Complex.norm_real,Real.norm_of_nonneg (o.positive l).le] at m
  have e := m.sub (r.bound s n (priorSite l N i o.base))
  unfold stepError
  simp only [Complex.real_smul]
  refine e.enlarge ?_
  rw [errorFee,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (o.maximal l) (unitFee_pos p).le)
    (mul_le_mul_of_nonneg_right v.bound (unitFee_pos p).le)

lemma TransferRow.slope (v : TransferRow p B i o H r) (s : SingleChart p.t)
    (w : Steps p V B q d) (t : i < d) :
    TestSlope p (stepError p B i o r) := by
  intro j
  have e : B i (expPoint p.t ((0:ℝ) • Ward.Scalar.basis j)) = 0 := by
    rw [zero_smul,Continuation.exp_zero,(w.step i t).unit]
  have u := o.jet s e (w.response i t j)
  have b := r.jet s (by simp) (ray_at (Ward.Scalar.basis j))
  have z := (u.const_smul (o.factor l)).sub b
  rw [v.acts,sub_self] at z
  exact z

def beforeError (p : Setup l τ k) (V : Views l N) (B : Moves l N) (i : ℕ)
    (o : Sensor (subGrid l N (i+1))) (r : Coefficients (subGrid l N i)) :=
  stepError p B i o r ∘ view p (V i)

theorem TransferRow.piece (v : TransferRow p B i o H r) (s : SingleChart p.t)
    (n : Narrow l p.t) (w : Steps p V B q d) (t : i < d) (X : Atlas l N) :
    Piece p (atlasStage l N X i) (V i) (rowCost p i N (priorSite l N i o.base))
      (errorFee p H) o.closed (beforeError p V B i o r) := by
  obtain ⟨F,c,h⟩ := v.input s n w t
  refine ⟨stepError p B i o r,
    ⟨priorSite l N i o.base,F,1,zero_le_one,fun _ => (one_mul _).symm.le,
      by rw [one_mul];exact c,h⟩,?_,v.slope s w t,?_,fun _ _ => rfl⟩
  · change stepError p B i o r 1 = 0
    rw [stepError,view,(w.step i t).unit,Continuation.exp_zero,
      Sensor.identity s,Coefficients.vanish s,smul_zero,sub_self]
  intro b U e y
  rw [stepError,Sensor.flat p b _ (flat ((w.step i t).vacuum U e y)),
    Coefficients.flat p (v.closed b) _ (flat y),smul_zero,sub_self]

#print axioms error_pos
#print axioms TransferRow.input
#print axioms TransferRow.slope
#print axioms TransferRow.piece

end YMCS.Marked.XJ.Match.Compatible.LocalLift
