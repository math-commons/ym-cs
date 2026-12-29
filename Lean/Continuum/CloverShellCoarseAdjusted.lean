import CloverShellCoarsePlateSum
import CloverShellCoarseSites
/-! Sum the grouped bands of the original signed product with a varying center. -/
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
variable {v₀ w₀ : Fin n → Index} {h l : ℕ} {B₀ : ℝ}

def plateAdjusted (β : ℝ) (k : ℤ) (m b : ℕ) (v₀ w₀ : Fin n → Index)
    (p : Fin n → Label) (z : ℕ → Fin n → ℂ) (s : ℕ) :=
  expectation β k (shifted β p (inBoxes (dim s m b) v₀ w₀) (z s))

theorem plateAdjusted_window (g : 0 < β) (t : 0 < i) (q : PlanePrice β l n i m b B)
    (n₀ : 0 < n) (e : r+(2*i+2*i*h) ≤ s) (m₀ : 8 ≤ r)
    (ma : 7 ≤ m) (ba : 7 ≤ b) (c : FitsBox i m b r v₀ w₀)
    (p : Fin n → Label) {z : ℕ → Fin n → ℂ} (w : 1 ≤ C)
    (z₀ : ∀ j, Window d s h (d/(2*i:ℕ):ℝ) C (fun t => z t j)) :
    Window d s h (d/(2*i:ℕ):ℝ) (plateCost n h B C)
      (plateAdjusted β l m b v₀ w₀ p z * pay β l m b (2*i)) := by
  refine (plate_sum n₀ (by positivity) w z₀
    (occupied_window g t q n₀ e (by omega) c p · d)).agree ?_
  intro j l₀
  have h₀ : Wide (dim j m b) := by
    intro z
    fin_cases z <;> simp [dim,Torus.Bridge.Chart.length] <;> omega
  simp only [Pi.mul_apply,plateAdjusted,develop h₀ g.le,sum_mul,weightedRead,sample_boxes,pay,mul_assoc]
end Unpaired

end YMCS.Marked.Shell
end
