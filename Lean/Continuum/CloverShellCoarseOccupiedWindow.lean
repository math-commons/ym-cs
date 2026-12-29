import CloverShellCoarseOccupancy
/-! All orders of period variation for the signed expectation of grouped clover bands. -/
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
variable {S₀ : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ}
variable {v w : Fin n → Index} {h l : ℕ}

theorem occupied_window (g : 0 < β) (t : 0 < i) (q : PlanePrice β l n i m b B)
    (n₀ : 0 < n) (e : r+(2*i+2*i*h) ≤ s) (m₀ : 0 < r) (c : FitsBox i m b r v w)
    (p : Fin n → Label) (a : Fin n → Choices β) (d : ℕ) :
    Window d s h (d/(2*i:ℕ):ℝ) (Real.exp (n*B-levelsOf a/n/32))
      (weightedRead β l m b (2*i) (groupProbe v w p a)) := by
  obtain ⟨X,z,z₀,u⟩ := occupied g t q n₀ m₀ c p a
  rw [z₀]
  apply window_of_power (by omega)
  intro j a z₁ y₁
  have := Nat.mul_le_mul_left (2*i) a
  exact charged_high g.le l m b d t X.inside (by omega) (charged_stack g.le l m b t u)
end Unpaired

end YMCS.Marked.Shell
end
