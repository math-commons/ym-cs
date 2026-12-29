import TwinWalk
/-!
# Only the signed trace contributes to the Haar average of all rotations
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


def baseline (b : Tag N n) : ℂ := ∫ G, (tag b G:ℂ) ∂prior N

theorem baseline_bound (n : ℕ) (N : Shape) :
    ∑ b : Tag N n, ‖baseline b‖^2 ≤ 1 := by
  refine contract (μ:=prior N) (fun b G => (tag b G:ℂ))
    (fun b => int_cont (Complex.continuous_ofReal.comp (tag_cont b))) ?_
  intro Z
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_tag,le_refl]

lemma averaged (h : Measurable T) (I : Laws M) (b : Tag N n) :
    (∫ G, response T I b G ∂prior N) = baseline b * I.trace := by
  have v : Measurable (fun p : Field M × Field N => p.2 * T p.1) :=
    measurable_snd.mul (h.comp measurable_fst)
  have j : Integrable (Function.uncurry fun V G => (tag b (G*T V):ℂ)*I.a V)
      ((prior M).prod (prior N)) := (I.ia.comp_fst (prior N)).bdd_mul
    ((Complex.continuous_ofReal.comp (tag_cont b)).measurable.comp v).aestronglyMeasurable
    (Eventually.of_forall fun _ => unit _ _)
  have a (V : Field M) : (∫ G, (tag b (G*T V):ℂ) ∂prior N) = baseline b := by
    have p : MeasurePreserving (fun G => G*T V) (prior N) (prior N) := by
      simpa only [one_mul] using (show MeasurePreserving (fun G => 1*G*T V)
        (prior N) (prior N) from Slice.fixed_frame _ _)
    exact Momentum.rearranged p (int_cont (Complex.continuous_ofReal.comp (tag_cont b)))
  unfold response coeff
  rw [← integral_integral_swap j]
  simp only [integral_mul_const,a,integral_const_mul]
  rfl

#print axioms averaged
#print axioms baseline_bound

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
