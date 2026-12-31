import ParityProfileLinear
/-!
# Polarized high-mode insertions for the inherited and the direct responses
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


open YMCS.Curvature.Jet.Response

open Contraction
abbrev Entry (s : PairStep 1) := Free s.l s.M × Axis × Free s.l s.M

def monomial (s : PairStep 1) (P : YMCS.Vertices.Parameters) (n : ℕ) (e : Entry s)
    (Y : Resolution.Draw s n) :=
  let X := BoundMarks.highClip P Y
  X e.1 e.2.1 * X e.2.2 e.2.1

variable (s) (P : YMCS.Vertices.Parameters) (n : ℕ)

lemma mono_meas (e : Entry s) : Measurable (monomial s P n e) := by
  have t (i : Free s.l s.M) : Measurable (fun X : Resolution.Draw s n =>
      BoundMarks.highClip P X i e.2.1) :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).measurable.comp
      ((YMCS.Vertices.Input.clip_meas P).comp (measurable_pi_apply (Sum.inl i)))
  exact (t e.1).mul (t e.2.2)

lemma mono_cap (e : Entry s) : ∃ D : ℝ, ∀ Y, ‖monomial s P n e Y‖ ≤ D := by
  refine ⟨(P.δ/P.t)*(P.δ/P.t),fun Y => ?_⟩
  have t (i : Free s.l s.M) : ‖BoundMarks.highClip P Y i e.2.1‖ ≤ P.δ/P.t :=
    (PiLp.norm_apply_le _ _).trans (by simpa using BoundMarks.highClip_mem P Y i)
  simp only [monomial,norm_mul]
  exact mul_le_mul (t _) (t _) (norm_nonneg _) ((norm_nonneg _).trans (t e.1))

def entry (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (e : Entry s) := scalar s T e.1 e.2.2

lemma linear_form : form s T (n:=n) P = combination (monomial s P n) (entry s T) := by
  funext Y
  simp only [form,law_colourForm,combination,Entry,Fintype.sum_prod_type,monomial,entry,mul_comm
    (scalar s T _ _)]

#print axioms mono_meas
#print axioms mono_cap
#print axioms linear_form
end YMCS.Torus.ParityClover.Flow
end
