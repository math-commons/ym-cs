import TwinDilate
/-!
# Reflection of an ordered product with the true link orientation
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

namespace Axes

open Prediction YMCS.LatticePaths
variable {x : Site N} {i : Axis}

def run (U : Field N) (i : Axis) (x : Site N) (n : ℕ) :=
  (links U).along x (YMCS.TreeQuotient.segment i n)

lemma pop (U : Field N) (i : Axis) (x : Site N) (n : ℕ) :
    run U i x (n+1) = U (x,i) * run U i (Torus.step x i) n := by
  unfold run YMCS.TreeQuotient.segment
  rw [List.replicate_succ,Links.along]
  rfl

lemma append (U : Field N) (i : Axis) (x : Site N) (n : ℕ) :
    run U i x (n+1) = run U i x n * U (x+n • d N i,i) := by
  induction n generalizing x with
  | zero => rw [pop,zero_smul,add_zero]; change _*1 = 1*_; simp
  | succ n ih =>
    rw [pop,ih,pop,mul_assoc, succ_nsmul]
    have a : Torus.step x i + n • d N i = x + (n • d N i + d N i) := by
      change x + d N i + _ = _
      abel
    rw [a]

lemma transverse (c : Cut N) (h : i ≠ c.axis) (U : Field N) (x : Site N) (n : ℕ) :
    run (c.mirror U) i x n = run U i (c.image x) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pop,pop,ih,c.image_step x h]
    simp [Cut.mirror,Cut.long,Cut.edge,Cut.foot,h]

lemma along_axis (c : Cut N) (U : Field N) (x : Site N) (n : ℕ) :
    run (c.mirror U) c.axis x n =
      (run U c.axis (c.image (x+n • d N c.axis)) n)⁻¹ := by
  induction n with
  | zero => simp [run,YMCS.TreeQuotient.segment,Links.along]
  | succ n ih =>
    rw [append,ih,succ_nsmul,← add_assoc,pop,mul_inv_rev]
    have a : x+n • d N c.axis+d N c.axis = Torus.step (x+n • d N c.axis) c.axis := rfl
    rw [a,c.image_back]
    simp [Cut.mirror,Cut.long,Cut.edge,Cut.foot]

theorem reverse (l : ℕ+) (c : Cut N) (U : Field (Cells.fine l N)) :
    Forest.straight l N ((lifted l c).mirror U) = c.mirror (Forest.straight l N U) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases h : i = c.axis
  · subst i
    change run ((lifted l c).mirror U) (lifted l c).axis (Cells.start l x) l.val = _
    rw [along_axis]
    have a : Cells.start l x + l.val • d (Cells.fine l N) (lifted l c).axis =
        Cells.start l (Torus.step x c.axis) := (aligned _ _).symm
    rw [a,image]
    simp only [Cut.mirror,Cut.edge,Cut.foot,Cut.long,decide_true,↓reduceIte]
    rfl
  change run ((lifted l c).mirror U) i (Cells.start l x) l.val = _
  rw [transverse (lifted l c) h, image]
  simp only [Cut.mirror,Cut.edge,Cut.foot,Cut.long,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
  rfl

#print axioms reverse

end Axes

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired

