import SignedFiveAlike
import SignedFiveCoreFact
/-! Products of local tests that equal one whenever nearby faces are small. -/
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

def Sensitive (x : Site N) (r : ℕ) (H : Comparison.Test N) :=
  ∀ U V, Alike x r U V → H.w U = H.w V

def Harmless (x : Site N) (r : ℕ) (t : ℝ) (H : Comparison.Test N) :=
  ∀ U, Calm U x r t → H.w U = 1

structure Mild (r : ℕ) (t : ℝ) (E : Finset (Site N)) (Y : Site N → Comparison.Test N) : Prop where
  loc : ∀ x, Sensitive x r (Y x)
  safe : ∀ x, x ∉ E → Harmless x r t (Y x)

lemma all_mild (N : Shape) (r : ℕ) (t : ℝ) :
    Mild r t ∅ (fun _ : Site N => Comparison.Test.sure N) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

def pairTest (F H : Comparison.Test N) : Comparison.Test N where
  w U := F.w U * H.w U
  meas := F.meas.mul H.meas
  lo U := mul_nonneg (F.lo U) (H.lo U)
  hi U := (mul_le_of_le_one_right (F.lo U) (H.hi U)).trans (F.hi U)

def checkFace (t : ℝ) (x : Site N) := (outerTests N t x).rest

lemma face_local (t : ℝ) (x : Site N) (a : 1 ≤ r) : Sensitive x r (checkFace t x) := by
  intro U V h
  exact congrArg (1-·) (outer_facial N t x U V (h _ (here x _))
    (fun i => h _ (((here x 0).next (i,false)).grow a)))

lemma face_safe (x : Site N) (a : 1 ≤ r) (h : v ≤ t) : Harmless x r v (checkFace t x) := by
  intro U c
  have b : (outerTests N t x).w U = 0 := by
    by_contra e
    obtain ⟨i,j,z⟩ := outer_forces N t x U e
    have g := c [] (show 0 < r from a) i j
    simp only [Links.endAt,List.map_nil,List.sum_nil,add_zero] at g
    exact z.not_ge (g.trans h)
  simp only [checkFace,Comparison.Test.rest,b,sub_zero]

end YMCS.Marked.Shell.LocalPhase
end
