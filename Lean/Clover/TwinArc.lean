import TwinTotal
/-!
# Unit quaternion circles with arbitrary axis
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

namespace Arc
open Matrix
variable {a b c t u : ℝ}

structure Direction where
  b : ℝ
  c : ℝ
  d : ℝ
  unit : b^2 + c^2 + d^2 = 1

def mat (p : Direction) (t : ℝ) : Block :=
  let x : ℂ := ⟨cos t,p.b*sin t⟩
  let y : ℂ := ⟨p.c*sin t,p.d*sin t⟩
  !![x,y;-conj y,conj x]

lemma form (p : Direction) (t : ℝ) : QuaternionForm (mat p t) := ⟨rfl,rfl⟩

lemma member (p : Direction) (t : ℝ) : mat p t ∈ SU := by
  have e : (mat p t).det = 1 := by
    rw [quaternion_det (form p t),← Complex.ofReal_one]
    congr 1
    change Complex.normSq ⟨cos t,p.b*sin t⟩ +
      Complex.normSq ⟨p.c*sin t,p.d*sin t⟩ = 1
    simp only [Complex.normSq_apply]
    linarith only [Real.sin_sq_add_cos_sq t,congrArg (· * sin t ^ 2) p.unit]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,e⟩
  rw [star_eq_conjTranspose,quaternion_adjugate (form p t),Matrix.mul_adjugate,e,one_smul]

def circle (p : Direction) (t : ℝ) : SU := ⟨_,member p t⟩

lemma unique {X Y : SU} (a : X.val 0 0 = Y.val 0 0) (b : X.val 0 1 = Y.val 0 1) :
    X = Y := by
  apply Subtype.ext
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [(quaternion X).1,(quaternion X).2,(quaternion Y).1,(quaternion Y).2,a,b]

lemma zero (p : Direction) : circle p 0 = 1 := by
  apply unique <;> change mat p 0 0 _ = (1:Block) 0 _ <;> simp [mat,Complex.ext_iff]

#print axioms member

end Arc

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
