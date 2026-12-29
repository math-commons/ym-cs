import LoopStepAbsorb
/-!
# Exponential stability of the measured ratio along the full sequence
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

variable {ι : Type*} {lmt : Filter ι} {W : ι → Shape} {β : ι → ℝ}
    {i j : Axis} {l : ℕ}

variable {A : ι → ℝ} {X Y P Q : ι → ℂ} {ε : ℝ}

theorem ratio_limit (u : Tendsto β lmt atTop) (v : Floor lmt β A) (p : 0 < ε)
    (h : ∀ᶠ x in lmt, A x ≤ 1 ∧ ‖Q x‖ ≤ 1 ∧
      ‖X x - A x‖ ≤ Real.exp (-ε*β x) ∧
      ‖Y x - A x‖ ≤ Real.exp (-ε*β x) ∧
      ‖P x - Q x‖ ≤ Real.exp (-ε*β x)) :
    ∀ᶠ x in lmt, X x * Y x ≠ 0 ∧
      ‖P x / (X x * Y x) - Q x / (A x:ℂ)^2‖ ≤ Real.exp (-(ε/5)*β x) := by
  have t : Tendsto (fun x => Real.exp (-(ε/5)*β x)) lmt (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (show -(ε/5)<0 by linarith) u)
  filter_upwards [v (ε/5) (by positivity),t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/14)),
    h] with x g k z
  have s := exp_absorb g k
  obtain ⟨a,b,c,d,e⟩ := z
  have r := ratio_price ((Real.exp_pos _).trans_le g) a s.1 b c d e
  exact ⟨r.1,r.2.trans s.2⟩

end Step

#print axioms Step.ratio_limit

end YMCS.Torus.WilsonLoop.Time
