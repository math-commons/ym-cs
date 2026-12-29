import SignedLeg

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {M : Shape} (o z : Site M)

def offset (i : Axis) := (z i - o i).valMinAbs
def first := walk o 0 (offset o z 0)
def second := walk (first o z) 1 (offset o z 1)

lemma finish : walk (second o z) 2 (offset o z 2) = z := by
  funext i
  fin_cases i <;> simp [second,first,walk,offset,d,zsmul_eq_mul]

lemma unchanged {i j : Axis} (h : j ≠ i) :
    offset o (z+d M i) j = offset o z j := by
  simp [offset,d,Pi.single_eq_of_ne h]

def close (i : Axis) := 2 * ((offset o z i).natAbs + 1) ≤ (M i).val

lemma changes (i : Axis) (h : close o z i) :
    offset o (z+d M i) i = offset o z i + 1 := by
  unfold close at h
  rw [offset,ZMod.valMinAbs_spec]
  constructor
  · simp [offset,d]
    abel
  · constructor <;> omega

variable {B : Type*} [AddCommGroup B] (A : Links M B)

def gauge := leg A o 0 (offset o z 0) + leg A (first o z) 1 (offset o z 1)
  + leg A (second o z) 2 (offset o z 2)

def gradient (i : Axis) := gauge o (z+d M i) A - gauge o z A

lemma first_next (h : close o z 0) :
    first o (z+d M 0) = first o z + d M 0 := by rw [first,changes o z 0 h,next,first]

lemma second_next₀ (h : close o z 0) :
    second o (z+d M 0) = second o z + d M 0 := by
  rw [second,unchanged o z (by decide : (1:Axis) ≠ 0),first_next o z h,shift,second]

lemma first_same {i : Axis} (h : 0 ≠ i) :
    first o (z+d M i) = first o z := by rw [first,unchanged o z h,first]

lemma second_next₁ (h : close o z 1) :
    second o (z+d M 1) = second o z + d M 1 := by
  rw [second,first_same o z (by decide),changes o z 1 h,next,second]

lemma second_same :
    second o (z+d M 2) = second o z := by
  rw [second,first_same o z (by decide),unchanged o z (by decide : (1:Axis) ≠ 2),second]

/-- After subtracting the gradient, at most two strips remain.
The identity is on the torus itself. Only the displaced coordinate
needs a no-wrap hypothesis. -/
lemma across₀ (h : close o z 0) :
    gradient o z A 0 - A z 0 =
      strip A (first o z) 0 1 (offset o z 1) + strip A (second o z) 0 2 (offset o z 2) := by
  rw [gradient,gauge,first_next o z h,second_next₀ o z h,changes o z 0 h,
    unchanged o z (by decide : (1:Axis) ≠ 0),unchanged o z (by decide : (2:Axis) ≠ 0),
    gauge,strip,strip,finish]
  simp only [leg,step,second,first]
  abel

lemma across₁ (h : close o z 1) :
    gradient o z A 1 - A z 1 = strip A (second o z) 1 2 (offset o z 2) := by
  rw [gradient,gauge,first_same o z (by decide),second_next₁ o z h,changes o z 1 h,
    unchanged o z (by decide : (0:Axis) ≠ 1),unchanged o z (by decide : (2:Axis) ≠ 1),
    gauge,strip,finish]
  simp only [leg,step,second]
  abel

lemma across₂ (h : close o z 2) : gradient o z A 2 = A z 2 := by
  rw [gradient,gauge,first_same o z (by decide),second_same,changes o z 2 h,
    unchanged o z (by decide : (0:Axis) ≠ 2),unchanged o z (by decide : (1:Axis) ≠ 2),
    gauge]
  simp only [leg,step,finish]
  abel

end
end YMCS.Ward.Path
