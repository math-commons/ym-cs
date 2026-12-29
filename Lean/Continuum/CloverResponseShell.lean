import CloverResponseOrthogonal
/-! A sum rule for response increments on concentric shells in fractional coordinates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def shellEnergy (ρ σ a β : ℝ) (x : Site N) (p : Label) :=
  power β (fun U => observable ρ a β 0 x p U - observable σ a β 0 x p U)

theorem shell_eq (q : ρ ≤ σ) (g : 0 ≤ β) (a : ℝ) (x : Site N) (p : Label) :
    shellEnergy ρ σ a β x p = signal ρ a β x p - signal σ a β x p := by
  have e : Region ρ x ⊆ Region σ x := fun _ h => enlarge h q
  have h := nested_difference e g (q_cont a β 0 x p)
  simp only [pure_relax] at h
  exact h

theorem shell_sum {r : ℕ → ℝ} (h : Monotone r) (g : 0 ≤ β)
    (a : ℝ) (x : Site N) (p : Label) (m : ℕ) :
    (∑ j ∈ range m, shellEnergy (r j) (r (j+1)) a β x p) =
      signal (r 0) a β x p - signal (r m) a β x p := by
  refine (sum_congr rfl fun j _ => shell_eq (h (Nat.le_succ j)) g a x p).trans ?_
  exact sum_range_sub' (fun j => signal (r j) a β x p) m

theorem shell_le {r : ℕ → ℝ} (h : Monotone r) (g : 0 ≤ β)
    (a : ℝ) (x : Site N) (p : Label) (m : ℕ) :
    (∑ j ∈ range m, shellEnergy (r j) (r (j+1)) a β x p) ≤ signal (r 0) a β x p := by
  rw [shell_sum h g]
  exact sub_le_self _ (power_nn _ _)

end YMCS.Marked.Replicas
end
