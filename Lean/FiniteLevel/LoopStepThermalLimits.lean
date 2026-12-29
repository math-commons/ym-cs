import LoopStepThermalShape
/-!
# Convergence of the exact unrestricted laws on one thermal refinement sequence
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Thermal
open YMCS.Marked.FiniteLevel.Depth YMCS.Contour Real
variable {D : YMCS.Marked.FiniteLevel.Depth.Data} {n i j : ℕ} {a : ℕ → ℝ} {C : ℝ}


open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {M : Shape} {I J : Laws M}

variable {l : ℕ+} {τ F : ℝ} {k : ℤ}

def grid (l : ℕ+) (M : Shape) : ℕ → Shape
  | 0 => M
  | i+1 => Cells.fine l (grid l M i)

theorem transport (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (F : ℝ) (s n j : ℕ) :
    ‖observedDensity l τ k (n+s) F M - observedDensity l τ k (j+s) F M‖ ≤
    ‖observedDensity l τ k n ((l.val:ℝ)^s*F) (grid l M s) -
      observedDensity l τ k j ((l.val:ℝ)^s*F) (grid l M s)‖ := by
  induction s generalizing n j with
  | zero => rw [pow_zero,one_mul,grid,Nat.add_zero,Nat.add_zero]
  | succ s ih =>
    rw [pow_succ',mul_assoc,grid,Nat.add_succ,Nat.add_succ,
      show (n+s).succ = n+1+s by omega,show (j+s).succ = j+1+s by omega]
    exact (ih (n+1) (j+1)).trans (observed_contract ..)

/-- One scale family is enough. The comparison does not require an
unmarked convergence or Cauchy assumption on arbitrary tori. -/
def Stops (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (F : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℕ, ∃ x : ℝ, 5 ≤ x ∧ exp (-x) < ε ∧
    ∃ J : ℕ → Laws (grid l M s), Coherent J ∧
      ∀ᶠ n in atTop, CapBudget (observed l τ k n ((l.val:ℝ)^s*F) (grid l M s)) (J n) x

theorem Stops.converges (h : Stops l τ k M F) :
    Tendsto (fun n => observedDensity l τ k n F M) atTop (𝓝 (observedLimit l τ k M F)) := by
  have c : CauchySeq (fun n => observedDensity l τ k n F M) := by
    rw [Metric.cauchySeq_iff]
    intro ε e
    obtain ⟨s,x,z,u,J,q,r⟩ := h ε e
    obtain ⟨d,f⟩ := q _ (show 0 < 3*exp (-(8*x)) by positivity)
    obtain ⟨a,g⟩ := eventually_atTop.1 r
    refine ⟨max d a + s,?_⟩
    intro i v j y
    rw [dist_eq_norm]
    let n := i-s
    let m := j-s
    have u₁ : n+s = i := by unfold n; omega
    have u₂ : m+s = j := by unfold m; omega
    rw [← u₁,← u₂]
    obtain ⟨_,b⟩ := (f n m (by unfold n; omega) (by unfold m; omega)).charged
    exact ((transport l τ k M F s n m).trans
      ((g n (by unfold n; omega)).compare (g m (by unfold m; omega)) b z)).trans_lt u
  obtain ⟨Z,v⟩ := cauchySeq_tendsto_of_complete c
  rw [observedLimit,v.limUnder_eq]
  exact v

theorem Stops.probes (h : Stops l τ k M F)
    {f : Field M → ℂ} (mf : Measurable f) {C : ℝ} (b : ∀ U, ‖f U‖ ≤ C) :
    Tendsto (fun n => (observed l τ k n F M).normalizedProbe f) atTop
      (𝓝 (∫ U, f U * observedLimit l τ k M F U ∂prior M)) :=
  observed_probe h.converges mf b

end Thermal

end Step

#print axioms Step.Thermal.transport
#print axioms Step.Thermal.Stops.converges
#print axioms Step.Thermal.Stops.probes

end YMCS.Torus.WilsonLoop.Time
