import JetPhaseSubtraction
/-!
# Integrability of the complete and the quadratic phase responses
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped ComplexConjugate Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)


variable (q : Quiet V tag v)
include row hv q

theorem moments (r : RealMarks V P tag v s) (i k : Fin n) :
    Moments (gaussian ι P) (curvature V P tag v s) (drift V P tag v s)
      (lead V P tag v s i) (cubic V P tag v s i) (lead V P tag v s k) (cubic V P tag v s k) := by
  exact ⟨(term_int V P tag v s row hv).im.congr (Eventually.of_forall (curvature_eq V P tag v s)),
    (one_int V P tag v s row hv q i).im.congr (Eventually.of_forall (r.one i)),
    (one_int V P tag v s row hv q k).im.congr (Eventually.of_forall (r.one k)),
    (two_int V P tag v s row hv q i k).im.congr (Eventually.of_forall (r.both i k))⟩

omit q in
theorem kernel_moments (r : RealMarks V P tag v s) (i k : Fin n) :
    Moments (gaussian ι P) (phase V P tag (keep V tag v) s) (fun _ => 0)
      (lead V P tag v s i) (cubic V P tag v s i) (lead V P tag v s k) (cubic V P tag v s k) := by
  let w := keep V tag v
  have ok (a) : ‖w a‖ ≤ 1 := by
    unfold w keep
    split
    · exact hv a
    simp
  have t := keep_real V P tag v s r
  have y := keep_quiet V tag v
  rw [← keep_lead V P tag v s i,← keep_lead V P tag v s k]
  refine ⟨(term_int V P tag w s row ok).im.congr (Eventually.of_forall t.action),?_,?_,?_⟩
  · simp only [zero_mul,zero_add]
    exact (one_int V P tag w s row ok y i).im.congr (Eventually.of_forall (t.one i))
  · simp only [zero_mul,zero_add]
    exact (one_int V P tag w s row ok y k).im.congr (Eventually.of_forall (t.one k))
  simp only [zero_mul,zero_add]
  exact (two_int V P tag w s row ok y i k).im.congr (Eventually.of_forall (t.both i k))

#print axioms moments
#print axioms kernel_moments
end YMCS.Curvature.Jet.Response
end
