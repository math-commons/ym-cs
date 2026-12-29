import CloverShellSmoothSum
/-! Product estimates for the original signed ensemble after subtracting a varying center at every insertion. -/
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

def adjusted (β : ℝ) (k : ℤ) (m b : ℕ) (x : Fin n → ℕ) (y : Fin n → Index)
    (p : Fin n → Label) (z : ℕ → Fin n → ℂ) (s : ℕ) :=
  expectation β k (shifted β p (spots (dim s m b) x y) (z s))

theorem adjusted_window (g : 0 < β) (t : 0 < i) (q : stripCap β l i m b B)
    (u : 0 ≤ B) (e : r+(2*i+2*i*h) ≤ s) (m₀ : 8 ≤ r)
    (ma : 7 ≤ m) (ba : 7 ≤ b) (v : Apart x) (a₀ : ∀ j, x j+8 < r) (c : ∀ j, y j 2 = 0)
    (p : Fin n → Label) {z : ℕ → Fin n → ℂ} (w : 1 ≤ C)
    (z₀ : ∀ j, Window d s h (d/(2*i:ℕ):ℝ) C (fun t => z t j)) :
    Window d s h (d/(2*i:ℕ):ℝ) (multiCost n h B C)
      (adjusted β l m b x y p z * pay β l m b (2*i)) := by
  refine (sum_window (by positivity) w z₀
    (strand_window g t q u e (by omega) v a₀ c p · d)).agree ?_
  intro j l₀
  have w₀ : Wide (dim j m b) := by
    intro z
    fin_cases z <;> simp [dim,Torus.Bridge.Chart.length] <;> omega
  simp only [Pi.mul_apply,adjusted,develop w₀ g.le,sum_mul,weightedRead,sample_tall,pay,mul_assoc]
end Unpaired

end YMCS.Marked.Shell
end
