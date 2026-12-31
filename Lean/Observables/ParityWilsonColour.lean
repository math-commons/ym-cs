import ParityWilsonMatrix
import ParityPhaseFlip
/-!
# The symmetric Wilson kernel is diagonal and scalar in colour

The calculation uses constant SU(2) rotations of the genuine
displaced links. It does not assume a Fourier representation.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open Torus.WilsonLoop.Marked.Ball YMCS.Triple Filter
open scoped Topology

lemma moved_phase (g : SU) :
    observed s T (act g X) = observed s T X := by
  have h : detAt s T (act g X) = detAt s T X := by
    rw [detAt,detAt,Torus.WilsonLoop.Marked.Ball.moved s.move T g X]
    simpa [determinant] using determinant_rotated (fun _ => g) (Comparison.displaced T s.ε X) 1
  rw [observed,observed,measured,measured,h]

lemma moved_kernel (g : SU) :
    wilsonKernel s T (act g X) = wilsonKernel s T X := by
  have r (t : ℝ) : t • act g X = act g (t • X) := by funext; simp [act]
  rw [wilsonKernel,wilsonKernel]
  apply congrArg (fun f : ℝ → ℝ => limUnder (𝓝[≠] (0:ℝ)) f)
  funext t
  simp only [Sparse.trial,← neg_smul]
  simp only [r,moved_phase]

lemma spoke_pulse {ι : Type} (i : ι) (a : Axis) :
    spoke (i,a) = Torus.WilsonLoop.Marked.Ball.pulse i a := by
  funext j
  ext b
  by_cases h : i = j <;> simp [spoke,Torus.WilsonLoop.Marked.Ball.pulse,unit,h,eq_comm]

variable (i j : Free s.l s.M) (b c : Axis)

lemma different (ne : c ≠ b) : responseEntry s T (i,b) (j,c) = 0 := by
  have eq : act (halfturn b) (probeAt (i,b) (j,c) 1) = probeAt (i,b) (j,c) (-1) := by
    funext x
    simp only [probeAt,spoke_pulse,act,Pi.smul_apply,Pi.add_apply,map_smul,map_add]
    by_cases h : i = x <;> by_cases e : j = x <;>
      simp [Torus.WilsonLoop.Marked.Ball.pulse,h,e,turn_generator,ne]
  rw [responseEntry,← eq,moved_kernel,sub_self]

lemma next_colour : responseEntry s T (i,b) (j,b) = responseEntry s T (i,b+1) (j,b+1) := by
  have eq (r : ℝ) : act wheel (probeAt (i,b) (j,b) r) = probeAt (i,b+1) (j,b+1) r := by
    funext x
    simp only [probeAt,spoke_pulse,act,Pi.smul_apply,Pi.add_apply,map_smul,map_add]
    by_cases h : i = x <;> by_cases e : j = x <;>
      simp [Torus.WilsonLoop.Marked.Ball.pulse,h,e,cycle_generator]
  rw [responseEntry,responseEntry,← eq,← eq,moved_kernel,moved_kernel]

def scalarEntry (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (i j : Free s.l s.M) :=
  responseEntry s T (i,0) (j,0)

theorem colours : responseEntry s T (i,b) (j,c) =
    if c = b then scalarEntry s T i j else 0 := by
  split
  · subst c
    unfold scalarEntry
    have u := next_colour T i j 0
    have w := next_colour T i j 1
    fin_cases b
    · rfl
    · exact u.symm
    · exact w.symm.trans u.symm
  exact different T i j b c ‹_›

theorem entry_symm (e f : Pin (Free s.l s.M)) :
    responseEntry s T e f = responseEntry s T f e := by
  have k (Y : Modes s.l s.M) : wilsonKernel s T (-Y) = wilsonKernel s T Y := by
    rw [wilsonKernel,wilsonKernel]
    apply congrArg (fun f : ℝ → ℝ => limUnder (𝓝[≠] (0:ℝ)) f)
    funext t
    simp [Sparse.trial,add_comm]
  have p : probeAt f e 1 = probeAt e f 1 := by simp [probeAt,add_comm]
  have q : probeAt f e (-1) = -probeAt e f (-1) := by simp [probeAt,← smul_neg]
  rw [responseEntry,responseEntry,p,q,k]

#print axioms colours
#print axioms entry_symm
end YMCS.Torus.ParityClover.Bare
end
