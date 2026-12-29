import TwinTranslated
/-!
# The full orbit under left translations obeys the same mixture formula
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

open Prediction

theorem mixture_at (G : Field N) (p : Continuous T) (q : Carries T) (J : Laws (Cells.fine l M))
    (b : Tag N n) (hβ : 0 ≤ β) :
    response T (J.out (Comparison.Cut.whole l M) hβ) b G =
      ∫ Z, response (predicted l T) J b (G*T Z) ∂noise M β := by
  simp only [response,coeff,Laws.out,Comparison.Cut.applyK, ← integral_const_mul]
  have q₀ : Measurable (fun V => G*T V) := measurable_const.mul p.measurable
  have m : Measurable (fun p : Field (Cells.fine l M) × Field M =>
      G*T p.2 * predicted l T p.1) :=
    (q₀.comp measurable_snd).mul ((measurable_p p.measurable l).comp measurable_fst)
  have z : Integrable (Function.uncurry fun U Z =>
      (tag b (G*T Z*predicted l T U):ℂ)*J.a U)
      ((prior (Cells.fine l M)).prod (noise M β)) :=
    (J.ia.comp_fst (noise M β)).bdd_mul
      ((Complex.continuous_ofReal.comp (tag_cont b)).measurable.comp m).aestronglyMeasurable
      (Eventually.of_forall fun _ => unit _ _)
  rw [← integral_integral_swap (joint_pushed q₀ J b hβ),
    ← integral_integral_swap z]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have c := transport p q (Vacuum.predict l M U) (fun Y => (tag b (G*Y):ℂ))
    (Complex.continuous_ofReal.comp ((tag_cont b).comp (continuous_const.mul continuous_id))) β
  simp only [Comparison.Cut.K,Comparison.Cut.whole,mul_one,Complex.real_smul,
    ← mul_assoc,integral_mul_const]
  simp only [← mul_assoc] at c
  exact congrArg (· * J.a U) c


#print axioms mixture_at

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
