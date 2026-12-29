import PatchSpin

/-!
# Quadratic cancellation of the scalar part for SU(2)
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}


def determinant (A : Blocks R) : Scalars R := fun a U => (A a U).det

lemma Fast.det (h : Fast R n A) : Holds R (n+n) (determinant A) := by
  rw [show determinant A = cell A 0 0 * cell A 1 1 - cell A 0 1 * cell A 1 0 by
    funext a U;exact Matrix.det_fin_two _]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

lemma det_offset (A : Block) : (A-1).det = A.det - A.trace + 1 := by
  simp [Matrix.det_fin_two,Matrix.trace_fin_two]
  ring

lemma scalar_drop (U : Spins R) :
    traceOn (embed R U - 1) = -determinant (embed R U - 1) := by
  funext a V
  change ((U a V).val-1).trace = -((U a V).val-1).det
  have t := (Matrix.mem_specialUnitaryGroup_iff.mp (U a V).property).2
  rw [Matrix.trace_sub,det_offset,t,Matrix.trace_fin_two (1:Block)]
  simp
  ring

lemma CloseToOne.trace (h : CloseToOne R n U) :
    Holds R (n+n) (traceOn (embed R U - 1)) := by
  rw [scalar_drop]
  exact h.at.det.neg

lemma CloseToOne.compensate (x : CloseToOne R n U) :
    Fast R (n+n) (embed R U⁻¹ - 1 + (embed R U - 1)) := by
  have e : embed R U⁻¹ - 1 + (embed R U - 1) =
      factor R (traceOn (embed R U - 1)) := by
    rw [inverse_eq]
    funext a V
    simp only [Pi.sub_apply,Pi.add_apply,Pi.one_apply,factor,traceOn,Matrix.trace_sub,
      sub_smul]
    rw [show (1:Block).trace = 1+1 by norm_num,add_smul,one_smul]
    abel
  rw [e]
  exact x.trace.factor

lemma CloseToOne.second (x : CloseToOne R n U) (y : CloseToOne R m V) :
    Fast R (n+m) (embed R (U*V) - 1 - ((embed R U - 1)+(embed R V - 1))) := by
  rw [map_mul]
  convert x.at.mul y.at using 1
  noncomm_ring

lemma CloseToOne.pow (h : CloseToOne R n U) (q : ℕ) : CloseToOne R n (U^q) := by
  induction q with
  | zero => rw [pow_zero]; exact close_one _ _
  | succ q z => rw [pow_succ]; exact z.mul h

lemma CloseToOne.expand (h : CloseToOne R n U) (q : ℕ) :
    Fast R (n+n) (embed R (U^q) - 1 - (q:ℂ) • (embed R U - 1)) := by
  induction q with
  | zero => simp only [pow_zero,map_one,Nat.cast_zero,zero_smul,sub_self];exact fast_zero _ _
  | succ q ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    convert ((h.pow q).second h).add ih using 1
    abel

#print axioms Fast.det
#print axioms det_offset
#print axioms scalar_drop
#print axioms CloseToOne.trace
#print axioms CloseToOne.compensate
#print axioms CloseToOne.second
#print axioms CloseToOne.pow
#print axioms CloseToOne.expand

end YMCS.Marked.XJ.Match.Compatible.LocalLift
