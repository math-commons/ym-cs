import CloverShellSmoothCoordinates
/-! High differences of an entire clover band product, with constants independent of all internal gaps. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {x : Fin n → ℕ} {y : Fin n → Index} {p : Fin n → Label}

theorem strand_window (g : 0 < β) (t : 0 < i) (q : stripCap β l i m b B)
    (u : 0 ≤ B) (e : r+(2*i+2*i*h) ≤ s) (m₀ : 0 < r)
    (v : Apart x) (a₀ : ∀ j, x j+8 < r) (c : ∀ j, y j 2 = 0)
    (p : Fin n → Label) (a : Fin n → Choices β) (d : ℕ) :
    Window d s h (d/(2*i:ℕ):ℝ) (Real.exp (n*B-levelsOf a/32))
      (weightedRead β l m b (2*i) (tall x y p a)) := by
  obtain ⟨X,z,z₀,w⟩ := segment_line (P:=Charged β l m b i B 7)
    (fun j => carried (y j) (pick β (p j) (a j))) (fun j => heightAt (a j))
    (fun j => ⟨carry_block ((good_pick g (p j) t (a j)).1 2) (by simp [c]),
      charged_pick g.le t q u (c j) (p j) (a j)⟩) v m₀ a₀
  unfold tall
  rw [z₀]
  apply window_of_power (by omega)
  intro j a z₁ y₁
  have := Nat.mul_le_mul_left (2*i) a
  exact charged_high g.le l m b d t X.inside (by omega) (charged_stack g.le l m b t w)
end Unpaired

end YMCS.Marked.Shell
end
