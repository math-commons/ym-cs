import TorusMarkMajorant
/-! Simultaneous, variable-defect tails, with no restriction on aspect ratios. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}

open Real
variable {A : ℝ}

def price (A α s β : ℝ) := exp A * β^11 * exp (-(α*s*β))

def Tails (k : ℤ) (m : ℕ) (α A : ℝ) :=
  ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N → ∀ s : ℝ, 0 ≤ s → ∀ e : Site N × Axis,
    probability (Torus.gauge β) e s ≤ price A α s β ∧
    probability (Torus.paired β k) e s ≤ price A α s β

theorem tails (k : ℤ) :
    ∃ m : ℕ, 4 ≤ m ∧ ∃ α A : ℝ, 0 < α ∧ 0 ≤ A ∧ Tails k m α A := by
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
  obtain ⟨m,α,A,_,u,q,⟨B,r,v⟩,_⟩ := b l ⟨t,rfl⟩ h d k
  refine ⟨max m 4,le_max_right _ _,α,A,u,q,?_⟩
  filter_upwards [eventually_ge_atTop B] with β y N a s t e
  have z : Tall m N := fun i => (le_max_left _ _).trans (a i)
  exact (v β y (by linarith) 0 N z).2.2 e s t

end YMCS.Marked.Stencil
end
