import UniformPlaquettes
import CloverReduced
import StripCutWordBandEventL2WilsonJoined
/-! Uniform bare face tails on every sufficiently long torus with the actual pure and paired determinants. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Torus.Vacuum.Forest

def Thin (k : ℤ) (m : ℕ) (c s : ℝ) :=
  ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N → ∀ e : Site N × Axis,
    probability (Torus.gauge β) e s ≤ Real.exp (-(c*β)) ∧
    probability (Torus.paired β k) e s ≤ Real.exp (-(c*β))

theorem bare_tails (k : ℤ) :
    ∃ m : ℕ, 4 ≤ m ∧ ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → Thin k m (α*s) s := by
  obtain ⟨L,b⟩ := YMCS.Descent.uniform_plaquettes (show (0:ℝ) < 1 by norm_num)
  obtain ⟨t,w⟩ := exists_nat_gt (max 32 L)
  let l : ℕ+ := ⟨2*t+1,by omega⟩
  have h : 32 ≤ l.val := by
    have v : (32:ℝ) < t := (le_max_left _ _).trans_lt w
    have g : 32 < t := by exact_mod_cast v
    change 32 ≤ 2*t+1
    omega
  have d : L < l.val := by
    have z : t ≤ l.val := by change t ≤ 2*t+1; omega
    exact ((le_max_right _ _).trans_lt w).trans_le (Nat.cast_le.mpr z)
  obtain ⟨m,α,A,_,u,_,_,f⟩ := b l ⟨t,rfl⟩ h d k
  refine ⟨max m 4,le_max_right _ _,α/2,by positivity,?_⟩
  intro s q
  obtain ⟨B,r,h⟩ := f s q
  filter_upwards [eventually_ge_atTop B] with β y N a e
  have z : Tall m N := fun i => (le_max_left _ _).trans (a i)
  have v := h β y (by linarith) 0 N z e
  rw [show α/2*s = α*s/2 by ring]
  exact v

end YMCS.Marked.Stencil
end
