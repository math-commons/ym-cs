import TwinCauchy
/-!
# Energy dissipation controls translated noise averages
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


lemma variance {μ : Measure (Field M)} [IsProbabilityMeasure μ]
    {f : Field M → ℂ} (hf : Continuous f) {m : ℂ} (e : (∫ Z, f Z ∂μ) = m) :
    (∫ Z, ‖f Z-m‖^2 ∂μ) = (∫ Z, ‖f Z‖^2 ∂μ)-‖m‖^2 := by
  have a : Integrable (fun x => ‖f x‖^2) μ := (hf.norm.pow 2).integrable_of_hasCompactSupport (μ:=μ) (.of_compactSpace _)
  have b := (hf.integrable_of_hasCompactSupport (μ:=μ) (.of_compactSpace _)).mul_const (conj m)
  have u (x : ℂ) : ‖x-m‖^2 = ‖x‖^2 + ‖m‖^2 - 2*(x*conj m).re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
    simp only [Complex.normSq_eq_norm_sq]
  simp only [u]
  have c : Integrable (fun x => ‖f x‖^2+‖m‖^2) μ := a.add (integrable_const _)
  have r : Integrable (fun x => (f x * conj m).re) μ := b.re
  have w : (∫ x, (f x * conj m).re ∂μ) = (∫ x, f x * conj m ∂μ).re :=
    Complex.reCLM.integral_comp_comm b
  rw [integral_sub c (r.const_mul _),integral_add a (integrable_const _),
    integral_const_mul,w,integral_mul_const,e,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,integral_const,probReal_univ,one_smul]
  ring

lemma cost_shift (hs : 0 ≤ β) {U : Field M} (e : 2*β*tax U ≤ S)
    {f : Field M → ℂ} (hf : Continuous f) {x y : ℂ}
    (hx : (∫ Z, f Z ∂noise M β) = x)
    (hy : (∫ Z, drift β U Z • f Z ∂prior M) = y) :
    ‖y-x‖^2 ≤ exp S * ((∫ Z, ‖f Z‖^2 ∂noise M β)-‖x‖^2) := by
  have a := price hs e (show Continuous fun z => f z - x from hf.sub continuous_const)
  simp only [smul_sub] at a
  have b : Integrable (fun z => drift β U z • f z) (prior M) :=
    int_cont ((drift_cont β U).smul hf)
  have c : Integrable (fun z => drift β U z • x) (prior M) :=
    int_cont ((drift_cont β U).smul continuous_const)
  rw [integral_sub b c,hy,integral_smul_const,
    drift_unit,one_smul,variance hf hx] at a
  exact a

#print axioms variance
#print axioms cost_shift

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
