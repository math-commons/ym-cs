import TwinFrame
/-!
# Average the translated deterministic coefficient over central link noise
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

def predicted (l : ℕ+) (T : Field M → Field N) := T ∘ (Vacuum.predict l M)

def moved (l : ℕ+) (T : Field M → Field N) (Z : Field M) (U : Field (Cells.fine l M)) :=
  T Z * predicted l T U

lemma measurable_p (e : Measurable T) (l : ℕ+) : Measurable (predicted l T) :=
  e.comp (meas_predict _ _)

lemma joint_moved (e : Measurable T) (J : Laws (Cells.fine l M)) (b : Tag N n) (β : ℝ) :
    Integrable (Function.uncurry fun U Z => (tag b (moved l T Z U):ℂ)*J.a U)
      ((prior (Cells.fine l M)).prod (noise M β)) := by
  have m : Measurable (fun p : Field (Cells.fine l M) × Field M => moved l T p.2 p.1) :=
    (e.comp measurable_snd).mul ((measurable_p e l).comp measurable_fst)
  exact (J.ia.comp_fst (noise M β)).bdd_mul
    ((Complex.continuous_ofReal.comp (tag_cont b)).measurable.comp m).aestronglyMeasurable
    (Eventually.of_forall fun _ => unit _ _)

lemma joint_pushed (e : Measurable T) (J : Laws (Cells.fine l M)) (b : Tag N n) (hβ : 0 ≤ β) :
    Integrable (Function.uncurry fun U V => (tag b (T V):ℂ)*
      ((Comparison.Cut.whole l M).K β U V • J.a U))
      ((prior (Cells.fine l M)).prod (prior M)) :=
  ((Comparison.Cut.whole l M).joint hβ J.ia).bdd_mul
    ((Complex.continuous_ofReal.comp (tag_cont b)).measurable.comp
      (e.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun _ => unit _ _)

theorem mixture (p : Continuous T) (q : Carries T) (J : Laws (Cells.fine l M))
    (b : Tag N n) (hβ : 0 ≤ β) :
    coeff T (J.out (Comparison.Cut.whole l M) hβ) b =
      ∫ Z, coeff (moved l T Z) J b ∂noise M β := by
  simp only [coeff,Laws.out,Comparison.Cut.applyK, ← integral_const_mul]
  rw [← integral_integral_swap (joint_pushed p.measurable J b hβ),
    ← integral_integral_swap (joint_moved p.measurable J b β)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have c := transport p q (Vacuum.predict l M U) (fun Y => (tag b Y:ℂ))
    (Complex.continuous_ofReal.comp (tag_cont b)) β
  simp only [Comparison.Cut.K,Comparison.Cut.whole,mul_one,Complex.real_smul,
    ← mul_assoc,integral_mul_const]
  exact congrArg (· * J.a U) c

#print axioms mixture

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
