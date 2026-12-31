import ParityFlowMatrix
/-!
# Gauge symmetry reduces the effective quadratic kernel to one real symmetric matrix
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open Torus.WilsonLoop.Marked.Ball YMCS.Triple Filter
open scoped Topology

lemma law_moved_phase (g : SU) :
    angle s T (act g X) = angle s T X := by

  have h : value s T (act g X) = value s T X := by
    rw [value,value,Torus.WilsonLoop.Marked.Ball.moved s.move T g X]
    exact s.cut.read.regular.a.inv _ _
  rw [angle,angle,relative,relative,h]

lemma law_moved_kernel (g : SU) :
    kernel s T (act g X) = kernel s T X := by
  have r (t : ℝ) : t • act g X = act g (t • X) := by funext; simp [act]
  rw [kernel,kernel]
  apply congrArg (fun f : ℝ → ℝ => limUnder (𝓝[≠] (0:ℝ)) f)
  funext t
  simp only [Sparse.trial,← neg_smul]
  simp only [r,law_moved_phase]

variable (i j : Free s.l s.M) (b c : Axis)

lemma law_different (ne : c ≠ b) : pinEntry s T (i,b) (j,c) = 0 := by
  have eq : act (halfturn b) (probeAt (i,b) (j,c) 1) = probeAt (i,b) (j,c) (-1) := by
    funext x
    simp only [probeAt,spoke_pulse,act,Pi.smul_apply,Pi.add_apply,map_smul,map_add]
    by_cases h : i = x <;> by_cases e : j = x <;>
      simp [Torus.WilsonLoop.Marked.Ball.pulse,h,e,turn_generator,ne]
  rw [pinEntry,← eq,law_moved_kernel,sub_self]

lemma law_next_colour : pinEntry s T (i,b) (j,b) = pinEntry s T (i,b+1) (j,b+1) := by
  have eq (r : ℝ) : act wheel (probeAt (i,b) (j,b) r) = probeAt (i,b+1) (j,b+1) r := by
    funext x
    simp only [probeAt,spoke_pulse,act,Pi.smul_apply,Pi.add_apply,map_smul,map_add]
    by_cases h : i = x <;> by_cases e : j = x <;>
      simp [Torus.WilsonLoop.Marked.Ball.pulse,h,e,cycle_generator]
  rw [pinEntry,pinEntry,← eq,← eq,law_moved_kernel,law_moved_kernel]

def scalar (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (i j : Free s.l s.M) :=
  pinEntry s T (i,0) (j,0)

theorem law_colours : pinEntry s T (i,b) (j,c) =
    if c = b then scalar s T i j else 0 := by
  split
  · subst c
    unfold scalar
    have u := law_next_colour T i j 0
    have w := law_next_colour T i j 1
    fin_cases b
    · rfl
    · exact u.symm
    · exact w.symm.trans u.symm
  exact law_different T i j b c ‹_›

theorem law_entry_symm (e f : Pin (Free s.l s.M)) :
    pinEntry s T e f = pinEntry s T f e := by
  have k (Y : Modes s.l s.M) : kernel s T (-Y) = kernel s T Y := by
    rw [kernel,kernel]
    apply congrArg (fun f : ℝ → ℝ => limUnder (𝓝[≠] (0:ℝ)) f)
    funext t
    simp [Sparse.trial,add_comm]
  have p : probeAt f e 1 = probeAt e f 1 := by simp [probeAt,add_comm]
  have q : probeAt f e (-1) = -probeAt e f (-1) := by simp [probeAt,← smul_neg]
  rw [pinEntry,pinEntry,p,q,k]

def law_colourForm (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  ∑ i, ∑ b : Axis, ∑ j, X i b * X j b * scalar s T i j

include v in
theorem law_colour_read
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    kernel s T X = law_colourForm s T X := by
  rw [matrix v T X h,formAt,law_colourForm]
  simp only [Pin,Fintype.sum_prod_type,law_colours,mul_ite,mul_zero,sum_ite_eq',mem_univ,
    ite_true,readPin]


#print axioms law_colours
#print axioms law_entry_symm
#print axioms law_colour_read
end YMCS.Torus.ParityClover.Flow
end
