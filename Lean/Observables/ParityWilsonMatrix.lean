import JetPinSeries
import ParityWilsonCumulant
/-!
# Wilson matrix entries from pairs of measured high coordinates

This is an identity for the actual quadratic phase on every finite
box. The entrywise error at finite amplitude is independent of the
number of high sites for fixed row parameters.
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


variable (i j : Pin (Free s.l s.M))

def responseEntry (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (i j : Pin (Free s.l s.M)) :=
  wilsonKernel s T (probeAt i j 1) - wilsonKernel s T (probeAt i j (-1))

def measuredEntry (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (i j : Pin (Free s.l s.M)) :=
  measuredQuad s T (probeAt i j 1) - measuredQuad s T (probeAt i j (-1))

def formAt {ι : Type} [Fintype ι] (K : Pin ι → Pin ι → ℝ) (X : ι → Colour.Triple) :=
  ∑ i, ∑ j, readPin X i * readPin X j * K i j

include v in
lemma probe_eq (bare : s.laws = Laws.start _ s.β 1) {r : ℝ} (hr : |r| ≤ 1) :
    wilsonKernel s T (probeAt i j r) = (sourceQuad v (probeAt i j r)).im := by
  refine kernel_eq v T _ bare ?_
  intro x
  simpa using probe_box v.P i j hr x

lemma pair_small {ι : Type} (x y : ι) : ({x,y} : Finset ι).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem entry_error (bare : s.laws = Laws.start _ s.β 1) :
    |measuredEntry s T i j - responseEntry s T i j| ≤
      68/3 * v.P.C * (v.P.t/v.P.r)^4 := by
  have bound (Y : Modes s.l s.M) (S : Finset (Free s.l s.M))
      (p : Sparse.pulse S Y) (small : S.card ≤ 2) :
      |measuredQuad s T Y - (sourceQuad v Y).im| ≤ 34/3 * v.P.C * (v.P.t/v.P.r)^4 := by
    refine (wilson_quadratic v T _ bare p (by omega)).trans ?_
    rw [Sparse.remainder]
    have b : (S.card:ℝ) ≤ 2 := by exact_mod_cast small
    have u : 0 ≤ v.P.C := zero_le_one.trans v.P.hc
    have h := mul_le_mul_of_nonneg_right b
      (show 0 ≤ v.P.C * (v.P.t/v.P.r)^4 by positivity)
    linarith only [h]
  have err (r : ℝ) (hr : |r| ≤ 1) :
      |measuredQuad s T (probeAt i j r) - wilsonKernel s T (probeAt i j r)| ≤
        34/3 * v.P.C * (v.P.t/v.P.r)^4 := by
    rw [probe_eq v T i j bare hr]
    exact bound _ _ (probe_pulse i j hr) (pair_small _ _)
  rw [measuredEntry,responseEntry,abs_le]
  constructor <;> linarith only [abs_le.mp (err 1 (by norm_num)),abs_le.mp (err (-1) (by norm_num))]

include v in
theorem matrix_read (bare : s.laws = Laws.start _ s.β 1)
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    wilsonKernel s T X = formAt (responseEntry s T) X := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  have e : sourceQuad v X = reconstruct (sourceQuad v) X := by
    apply Sparse.polar _ v.P _ X (BoundMarks.vacuum_bound s.p.s₂ b) row
    · intro a j
      exact ⟨_,fun _ => rfl⟩
    intro i
    simpa using h i
  rw [kernel_eq v T X bare h,e]
  simp only [reconstruct,formAt,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,mul_zero,add_zero,sub_zero,Complex.sub_im,responseEntry,
    probe_eq v T _ _ bare (by norm_num : |(1:ℝ)| ≤ 1),
    probe_eq v T _ _ bare (by norm_num : |(-1:ℝ)| ≤ 1)]

#print axioms entry_error
#print axioms matrix_read
end YMCS.Torus.ParityClover.Bare
end
