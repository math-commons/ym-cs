import JetCarryLadder
import ParityFirstClover
import TorusMarkUniform
/-!
# The centered bare clover, including its reference constant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open YMCS.MarkedIntegral (Bounded)
open YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile (initial_probe)
variable {β a d : ℝ} {k : ℤ} {p : Setup l τ k}
  (m : ℕ+) (e : Label) (q : Site (cube m))

theorem probe_zero (hb : 0 < β) :
    (Laws.start (cube m) β k).normalizedProbe (field a β k m d e q) = 0 := by
  let I := Laws.start (cube m) β k
  let f := fun U => Y β U q e
  let u := (d:ℂ)^3 / (a:ℂ)^3
  by_cases ht : I.trace = 0
  · change I.normalizedProbe _ = _
    rw [Laws.normalizedProbe,ht,div_zero]
  have t : I.normalizedProbe f = Torus.center β k m e :=
    (initial_probe β k f).trans (target_const β k e q 0)
  have b : Bounded f := ⟨(Y_continuous β q e).measurable,β,hb.le,fun U =>
    Stencil.Y_bound hb.le U q e⟩
  have eq := subtract_probe I ht b (Torus.center β k m e)
  rw [t,sub_self] at eq
  let y := fun U => f U - Torus.center β k m e
  have r : field a β k m d e q = fun U => u*y U := by
    funext U
    unfold field Q y f u
    ring
  rw [r,show I.normalizedProbe (fun U => u*y U) = u*I.normalizedProbe y by
    rw [Laws.normalizedProbe,Laws.normalizedProbe,← mul_div_assoc,Laws.probe,Laws.probe,
      ← integral_const_mul]; simp only [mul_assoc]]
  exact (congrArg (u * ·) eq).trans (mul_zero _)

lemma span_bound (x : Site N) (ha : 0 < a) (hb : 0 < β) (hd : 0 < d)
    {z : ℝ} (scale : d/a = z*β) (r : Rule p) :
    PricedField (r.cap * Carry.units z β) (Carry.center (field a β k m d e x)) := by
  refine ⟨(valid m e x).1.1.sub measurable_const,fun U => ?_⟩
  have y : ‖Y β U x e - Y β 1 x e‖ ≤ β+β := (norm_sub_le _ _).trans
    (add_le_add (Stencil.Y_bound hb.le _ _ _) (Stencil.Y_bound hb.le _ _ _))
  have eq : Carry.center (field a β k m d e x) U =
      ((d:ℂ) / (a:ℂ))^3 * (Y β U x e - Y β 1 x e) := by
    unfold Carry.center field Q
    ring
  rw [eq,norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hd.le,
    Real.norm_of_nonneg ha.le,Carry.units,← scale]
  have u : 2 ≤ r.cap := by unfold Rule.cap; linarith [r.size]
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (d/a)^3)).trans ?_
  rw [← two_mul,mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_right u (by positivity)

#print axioms probe_zero
#print axioms span_bound
end YMCS.Torus.ParityClover.Bare
end
