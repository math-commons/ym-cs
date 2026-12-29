import CloverShellCutSum
/-! Band means for the original complex law. A finite sum of them recovers the exact mean after translating the center. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

lemma sample_cont (β : ℝ) (N : Shape) (p : Label) (σ : ℝ) (j : ℕ) :
    Continuous (sample N (band β p σ j)) := by
  have c : Continuous (inserted β p) :=
    continuous_const.mul ((feature_cont (n:=1) 0 p).comp inner_cont)
  have d := (Complex.continuous_re.comp c).comp (input_cont (N:=N))
  exact Complex.continuous_ofReal.comp
    (continuous_const.min (continuous_const.max ((continuous_const.mul d).sub continuous_const)))

lemma gap_cont (β : ℝ) (N : Shape) (p : Label) (j : ℕ) :
    Continuous (gapBand β N p j) :=
  (sample_cont β N p 1 j).sub (sample_cont β N p (-1) j)

def bandMean (β : ℝ) (k : ℤ) (N : Shape) (p : Label) (j : ℕ) :=
  expectation β k (gapBand β N p j)

def partialMean (β : ℝ) (k : ℤ) (N : Shape) (p : Label) (m : ℕ) :=
  ∑ j ∈ range m, bandMean β k N p j

lemma mean_range {α : Type} (A : Finset α) (f : α → Field N → ℂ)
    (b : ∀ j, Continuous (f j)) (β : ℝ) (k : ℤ) :
    expectation β k (fun U => ∑ j ∈ A, f j U) = ∑ j ∈ A, expectation β k (f j) := by
  have t (j : α) (_ : j ∈ A) := weighted (b j) β k
  simp only [expectation,Finset.mul_sum]
  rw [integral_finsetSum _ t,sum_div]

lemma exact_mean (w : Wide N) (a : 0 ≤ β) (k : ℤ) (x : Site N) (p : Label) :
    target β k p x = partialMean β k N p ⌈β⌉₊ := by
  rw [target_const β k p x (pivot N),partialMean]
  unfold bandMean
  rw [← mean_range _ _ (gap_cont β N p)]
  simp only [gap_sum w a]
  rfl

lemma bandMean_le (β : ℝ) (k : ℤ) (N : Shape) (p : Label) (j : ℕ) :
    ‖bandMean β k N p j‖ ≤ readout β k N (band β p 1 j) + readout β k N (band β p (-1) j) := by
  unfold bandMean gapBand
  rw [avg_sub (sample_cont _ _ _ _ _) (sample_cont _ _ _ _ _)]
  exact norm_sub_le _ _

end Unpaired

end YMCS.Marked.Shell
end
