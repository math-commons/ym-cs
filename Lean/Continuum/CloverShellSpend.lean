import CloverShellFiniteSupport
/-! Explicit volume factor for the actual signed correction from integration of one vertex. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

def residual (x : Site N) (β : ℝ) (k : ℤ) (f : Field N → ℂ) :=
  expectation β k f - expectation β k (relax {x} β f)

lemma variance_price (g : 0 ≤ β) (k : ℤ) (N : Shape) : 0 ≤ ratio N β k ^ 2 - 1 := by
  rw [← weight_residual g]
  exact power_nn _ _

theorem local_saving (g : 0 ≤ β) (k : ℤ) (x : Site N) (b : Continuous f)
    {A : Finset (Site N)} (q : confined A f) {d : ℕ} (s : A.card ≤ d) :
    Fintype.card (Site N) * ‖residual x β k f‖^2 ≤
      (ratio N β k ^ 2 - 1) * (((d:ℝ)+16) * power β f) := by
  refine (saving g k (projects_relax {x} β b) (few_singleton q β x)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (power_nn _ _))
    (variance_price g k N)
  exact_mod_cast (overlaps_card x A).trans (Nat.add_le_add_right s 16)

end YMCS.Marked.Shell
end
