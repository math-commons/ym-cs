import TorusStressSampling
/-! The raw one-step list uses the signed partition data only, independent of any reference cube. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

lemma bare_axis (k : ℤ) (m j : ℕ) {β : ℝ} (b : 0 ≤ β) :
    AxisTrace (fun n => leafLog β k n m j) := by
  simpa only [mul_one,ShortTrace.normalized,mul_zero,sub_zero,leafLog] using
    wilson b k 0 m j one_pos

def bareList (k : ℤ) (β : ℝ) (m j : ℕ) :=
  if b : 0 ≤ β then (axis_list (bare_axis k m j b)).choose else (fun _ => 0)

lemma bare_valid (k : ℤ) (m j : ℕ) {β : ℝ} (b : 0 ≤ β) :
    TwoStep (fun n => leafLog β k n m j) (bareList k β m j) := by
  rw [bareList,dif_pos b]
  exact (axis_list (bare_axis k m j b)).choose_spec

lemma TwoStep.shift {F : ℕ → ℝ} (h : TwoStep F X) (a : ℝ) :
    TwoStep (fun n => F n - n*a) (fun i => exp (-a) * X i) := by
  refine ⟨fun i => mul_nonneg (exp_pos _).le (h.1 _),
    fun _ _ d => mul_le_mul_of_nonneg_left (h.2.1 d) (exp_pos _).le,fun n p => ?_⟩
  have e := (h.2.2 n p).mul_left (exp (-a)^n)
  rw [← exp_nat_mul,← exp_add,show (n:ℝ)* -a + F n = F n - n*a by ring] at e
  simpa only [mul_pow,exp_nat_mul] using e

end YMCS.Marked.Stress
end
