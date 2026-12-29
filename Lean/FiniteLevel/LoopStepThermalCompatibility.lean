import LoopStepThermalLimits
/-!
# Compatibility of the signed return chain with observation convergence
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

/-- F r records the r-th restriction followed by the remaining positive
unrestricted kernels down to the common stop. -/
def Paid (I J : Laws M) (x : ℝ) : Prop :=
  ∃ (D : YMCS.Marked.FiniteLevel.Depth.Data) (n i : ℕ) (a : ℕ → ℝ) (C : ℝ),
    Witness D n a C ∧ i+1 ≤ n ∧ 32*a (i+1) ≤ a i ∧
    x = 3*C*a (i+1) ∧ I.trace = D.original ∧ J.mass = D.T (i+1) ∧
    ∃ F : ℕ → DensitySpace M, F (i+1) = asDensity J ∧
      ‖asDensity I - F 0‖ ≤ exp (C*a 0) * (exp (-4*C*a 0) * D.T 0) ∧
      ∀ j, j < i+1 → ‖F j - F (j+1)‖ ≤ exp (C*a j) * (D.h j * D.M j)

theorem Paid.budget {x : ℝ} (q : Paid I J x) : CapBudget I J x := by
  obtain ⟨_,_,_,_,_,w,v,u,rfl,tr,mass,_,last,start,h⟩ := q
  exact w.receipt v u tr mass last start h

variable {l : ℕ+} {τ F : ℝ} {k : ℤ}

theorem sufficient {x : ℕ → ℝ} (h : Tendsto x atTop atTop)
    (r : ∀ᶠ s in atTop, ∃ J : ℕ → Laws (grid l M s), Coherent J ∧
      ∀ᶠ n in atTop, Paid (observed l τ k n ((l.val:ℝ)^s*F) (grid l M s)) (J n) (x s)) :
    Stops l τ k M F := by
  intro ε e
  have b : Tendsto (fun s => exp (-(x s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  obtain ⟨s,u,v,J,c,p⟩ :=
    ((h.eventually (eventually_ge_atTop 5)).and ((b.eventually (gt_mem_nhds e)).and r)).exists
  exact ⟨s,x s,u,v,J,c,p.mono fun _ z => z.budget⟩

theorem physical {B : ℝ} (g : 1 < l.val) (u : 0 < B)
    (r : ∀ᶠ s in atTop, ∃ J : ℕ → Laws (grid l M s), Coherent J ∧
      ∀ᶠ n in atTop, Paid (observed l τ k n ((l.val:ℝ)^s*F) (grid l M s)) (J n)
        ((l.val:ℝ)^s*B)) :
    Tendsto (fun n => observedDensity l τ k n F M) atTop (𝓝 (observedLimit l τ k M F)) := by
  have t : Tendsto (fun s : ℕ => (l.val:ℝ)^s*B) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < l.val by exact_mod_cast g)).atTop_mul_const u
  exact (sufficient t r).converges

end Thermal

end Step

#print axioms Step.Thermal.Paid.budget
#print axioms Step.Thermal.sufficient
#print axioms Step.Thermal.physical

end YMCS.Torus.WilsonLoop.Time
