import JetStationaryExtension
/-!
# Bounded measurable gauge representatives for all rated chart observables
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
def readChart (p : Setup l τ k) (f : Field M → ℂ) (u : AngleBox M p.c) :=
  f (expPoint p.t u.val)

variable {x : Site M}

lemma readChart_cont (v : Rated p x f b) : Continuous (readChart p f) := by
  obtain ⟨z,X,_,e⟩ := v
  have t := (cube_series p X).add (continuous_const (y:=z))
  refine t.congr (fun u => ?_)
  have a := unit_box (u.property.trans (chart_small p).le)
  have q := (YMCS.SeriesGradient.eval_eq X u.val a).trans (e u.val u.property a)
  exact (congrArg (· + z) q).trans (sub_add_cancel _ _)

lemma extend_measurable (v : Rated p x f b) (o : OnOrbits p f) :
    Measurable (extendPatch p f) := by
  apply measurable_of_isClosed
  intro S closed
  let C := seen p M (readChart p f) Set.univ
  have e : extendPatch p f ⁻¹' S = seen p M (readChart p f) S ∪
      (Cᶜ ∩ (fun _ => (0:ℂ)) ⁻¹' S) := by
    ext U
    change extendPatch p f U ∈ S ↔ (∃ u, Presents p U u ∧ readChart p f u ∈ S) ∨
      (U ∉ C ∧ (0:ℂ) ∈ S)
    by_cases h : ∃ u, Presents p U u
    · obtain ⟨u,q⟩ := h
      constructor
      · exact fun a => Or.inl ⟨u,q,by rwa [extend_value o q] at a⟩
      rintro (⟨w,c,t⟩ | ⟨k,_⟩)
      · rw [extend_value o c]
        exact t
      exact False.elim (k ⟨u,q,trivial⟩)
    rw [extendPatch,dif_neg h]
    exact ⟨fun w => Or.inr ⟨fun ⟨u,q,_⟩ => h ⟨u,q⟩,w⟩,
      by rintro (⟨u,c,_⟩ | ⟨_,k⟩); exact False.elim (h ⟨u,c⟩); exact k⟩
  rw [e]
  have q := readChart_cont v
  exact (seen_closed p M q closed).measurableSet.union
    ((seen_closed p M q isClosed_univ).measurableSet.compl.inter
      (measurable_const closed.measurableSet))

lemma extend_valid (v : Rated p x f b) (o : OnOrbits p f) :
    Bounded (extendPatch p f) ∧ GaugeFixed (extendPatch p f) := by
  obtain ⟨z,e⟩ := v.point
  refine ⟨⟨extend_measurable v o,|b|+‖z‖,by positivity,fun U => ?_⟩,extend_fixed o⟩
  unfold extendPatch
  split
  next h =>
    have a := e h.choose.val h.choose.property
    exact (norm_le_norm_sub_add _ z).trans (add_le_add (a.trans (le_abs_self b)) le_rfl)
  rw [norm_zero]
  positivity

#print axioms readChart_cont
#print axioms extend_valid
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
