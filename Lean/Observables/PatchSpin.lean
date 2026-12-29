import PatchBlock

/-!
# Exact SU(2) operations and controlled errors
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


def embed (R : Family p α) : Spins R →* Blocks R where
  toFun U a V := (U a V).val
  map_one' := rfl
  map_mul' _ _ := rfl

def Agrees (R : Family p α) (n : ℕ) (U V : Spins R) :=
  Fast R n (embed R U - embed R V)

def CloseToOne (R : Family p α) (n : ℕ) (U : Spins R) := Agrees R n U 1

lemma inverse_eq (U : Spins R) :
    embed R U⁻¹ = factor R (traceOn (embed R U)) - embed R U := by
  funext a W
  change ((U a W)⁻¹).val = (U a W).val.trace • (1:Block) - (U a W).val
  rw [inv_adjugate,Matrix.adjugate_fin_two,Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma Agrees.inv (h : Agrees R n U V) : Agrees R n U⁻¹ V⁻¹ := by
  have a : Fast R n (embed R U - embed R V) := h
  unfold Agrees
  rw [inverse_eq,inverse_eq,show
      (factor R (traceOn (embed R U)) - embed R U) -
      (factor R (traceOn (embed R V)) - embed R V) =
      factor R (traceOn (embed R U - embed R V)) - (embed R U - embed R V) from ?_]
  · exact a.trace.factor.sub a
  funext x y
  simp only [Pi.sub_apply,traceOn,factor,Matrix.trace_sub,sub_smul]
  abel

lemma agrees_self (U : Spins R) (n : ℕ) : Agrees R n U U := by
  rw [Agrees,sub_self]
  exact fast_zero _ _

lemma Agrees.symm (h : Agrees R n U V) : Agrees R n V U := by
  unfold Agrees at *
  rw [← neg_sub]
  exact h.neg

lemma Agrees.trans (h : Agrees R n U V) (k : Agrees R n V W) :
    Agrees R n U W := by
  unfold Agrees at *
  rw [← sub_add_sub_cancel _ (embed R V)]
  exact h.add k

lemma Agrees.weaken (h : Agrees R n U V) (e : q ≤ n) : Agrees R q U V :=
  Fast.weaken h e

lemma CloseToOne.at (h : CloseToOne R n U) : Fast R n (embed R U - 1) := by
  simpa only [CloseToOne,Agrees,map_one] using h

lemma close_of (h : Fast R n (embed R U - 1)) : CloseToOne R n U := by
  simpa only [CloseToOne,Agrees,map_one] using h

lemma CloseToOne.bounded (h : CloseToOne R n U) : Fast R 0 (embed R U) := by
  simpa only [sub_add_cancel] using (h.at.weaken (Nat.zero_le _)).add (fast_one R)

lemma CloseToOne.inv (h : CloseToOne R n U) : CloseToOne R n U⁻¹ := by
  simpa only [inv_one,CloseToOne] using Agrees.inv h

lemma CloseToOne.weaken (h : CloseToOne R n U) (e : q ≤ n) : CloseToOne R q U :=
  Agrees.weaken h e

lemma Agrees.left (h : Agrees R n U V) (w : CloseToOne R m W) :
    Agrees R n (W*U) (W*V) := by
  rw [Agrees,map_mul,map_mul,← mul_sub]
  exact w.bounded.left h

lemma Agrees.right (h : Agrees R n U V) (w : CloseToOne R m W) :
    Agrees R n (U*W) (V*W) := by
  rw [Agrees,map_mul,map_mul,← sub_mul]
  exact Fast.right h w.bounded

lemma CloseToOne.mul (a : CloseToOne R n U) (b : CloseToOne R n V) :
    CloseToOne R n (U*V) := by
  have t : Agrees R n (U*V) (1*V) := Agrees.right a b
  rw [one_mul] at t
  exact t.trans b

lemma close_one (R : Family p α) (n : ℕ) : CloseToOne R n 1 := agrees_self _ _

lemma Agrees.both (h : Agrees R n U V) (w : Agrees R n W Z)
    (a : CloseToOne R m V) (b : CloseToOne R q W) :
    Agrees R n (U*W) (V*Z) := (h.right b).trans (w.left a)

lemma CloseToOne.flip (a : CloseToOne R n U) (b : CloseToOne R m V) :
    Agrees R (n+m) (U*V) (V*U) := by
  have w := b.at.mul a.at
  rw [Nat.add_comm] at w
  have r := (a.at.mul b.at).sub w
  rw [Agrees,map_mul,map_mul]
  convert r using 1
  noncomm_ring

lemma CloseToOne.same (a : CloseToOne R n U) (b : Agrees R m V U) (e : n ≤ m) :
    CloseToOne R n V := (b.weaken e).trans a

lemma expand_left (a : CloseToOne R n U) (b : CloseToOne R m V) :
    Agrees R (n+m) (U*V*U⁻¹) V := by
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using (a.flip b).right a.inv

#print axioms inverse_eq
#print axioms Agrees.inv
#print axioms agrees_self
#print axioms Agrees.symm
#print axioms Agrees.trans
#print axioms Agrees.weaken
#print axioms CloseToOne.at
#print axioms close_of
#print axioms CloseToOne.bounded
#print axioms CloseToOne.inv
#print axioms CloseToOne.weaken
#print axioms Agrees.left
#print axioms Agrees.right
#print axioms CloseToOne.mul
#print axioms close_one
#print axioms Agrees.both
#print axioms CloseToOne.flip
#print axioms CloseToOne.same
#print axioms expand_left

end YMCS.Marked.XJ.Match.Compatible.LocalLift
