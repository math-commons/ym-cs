import LevelDualDisk
import LevelSpreadBudget
/-!
# A phase coefficient proportional to level over inverse coupling suffices
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
variable {γ : Type} [Fintype γ] (U : Input ι γ r) (z : ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {L H : Modes l M → ℂ} {κ b R : ℝ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
variable {β τ D : ℝ} {k : ℕ}

def Pair (ε D β : ℝ) (k : ℕ) (r : ℝ) (P : Modes l M → ℂ) :=
  Represents (ε/2) r (fun X => ((P X).re : ℂ)) ∧
  Represents (D*k/β) r (fun X => ((P X).im : ℂ))

theorem Pair.both (h : Pair ε D β k r P) (n : 0 < ε) (d : 0 ≤ D)
    (p : 0 < τ) (q : 4*D ≤ τ*ε) (g : 0 < β) :
    Both ε r (Joint.radius β τ k) P := by
  refine ⟨D*k/β,by positivity,?_,h⟩
  by_cases z : k = 0
  · simp [z]
    positivity
  have kp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have a : 2*Joint.radius β τ k*(D*k/β) = 2*D/τ := by
    rw [Joint.radius]
    field_simp
  rw [a,div_le_iff₀ p]
  linarith

theorem ample (l : ℕ+) (K D : ℝ) (he : 0 < ε) (hk : 0 < κ) :
    ∃ τ, 0 < τ ∧ Spread.Rates l K τ κ ∧ 4*D ≤ τ*ε := by
  obtain ⟨u,p,⟨g,b,f⟩⟩ := Spread.rates l K hk
  let τ := max u (4*D/ε)
  have a : u ≤ τ := le_max_left _ _
  exact ⟨τ,p.trans_le a,⟨g.trans (mul_le_mul_of_nonneg_right a hk.le),
    b.trans (div_le_div_of_nonneg_right a (by positivity)),f.trans a⟩,
    (div_le_iff₀ he).mp (le_max_right _ _)⟩

#print axioms Pair.both
#print axioms ample

end Source

end YMCS.Level.PureGuard
