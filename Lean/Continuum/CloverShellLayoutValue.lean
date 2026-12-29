import CloverShellLayoutRawTime
/-! Pass the difference of complex signed expectations to the true regulator, including negative levels. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
lemma value_limit (p : 0 ≤ β) (l : ℕ) (N : Shape) (f : Probe) :
    Tendsto (fun j => valueAt β l j N f) atTop (𝓝 (expectation β l (sample N f))) := by
  have a := (signed_limit p (l:ℤ) N).ofReal
  rw [Int.natAbs_natCast,← (partition_lower p N (l:ℤ)).1] at a
  exact (marked_limit p l N f).div a (by intro e; have := (strict_trace N p (l:ℤ)).2; rw [e,Complex.zero_re] at this; exact lt_irrefl _ this)

lemma unreverse (β : ℝ) (k : ℤ) (N : Shape) (f : Probe) :
    expectation β (-k) (sample N f) = conj (expectation β k (sample N f)) := by
  rw [← Complex.star_def,Reversal.conjugate_expectation]
  simp only [sample,Complex.star_def,Complex.conj_ofReal]
  rfl

lemma pair_limit (p : 0 ≤ β) (k : ℤ) (N M : Shape) (f : Probe) :
    Tendsto (fun j => ‖valueAt β k.natAbs j N f - valueAt β k.natAbs j M f‖) atTop
      (𝓝 ‖expectation β k (sample N f) - expectation β k (sample M f)‖) := by
  have a := ((value_limit p k.natAbs N f).sub (value_limit p k.natAbs M f)).norm
  rw [Int.natCast_natAbs] at a
  by_cases h : k < 0
  · rw [abs_of_neg h,unreverse,unreverse,← map_sub,Complex.norm_conj] at a
    exact a
  rwa [abs_of_nonneg (le_of_not_gt h)] at a

end Unpaired

end YMCS.Marked.Shell
end
