import CloverShellChargePayment
/-! Uniform local estimates for the unpaired signed functional at every integer level, independent of threshold, lattice spacing and test. -/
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
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {f : Probe} {C s : ℝ}

def cellTariff (k : ℤ) (r : ℕ) := ((r:ℝ)+1)^3 * tariff k

lemma terminal_cell (g : 0 ≤ β) (k : ℤ) (r : ℕ) (h : 0 < i) (f : Probe) :
    readout β k (board r i) f ≤ Real.exp (((2*i:ℕ):ℝ)^3 * cellTariff k r) := by
  refine ((terminal_bound g k _ f).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (pure_at_most_one g _ _))).trans_eq ?_
  rw [board_volume r h,cellTariff]
  congr 1
  ring

theorem local_uniform (k : ℤ) (h : L ∈ sizes) (r : ℕ) {ε : ℝ} (q : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ f : Probe, (∀ t, block r t f) →
      readout (beta 1 o.a) k o.sides f ≤ Real.exp (cellTariff k r + ε) := by
  obtain ⟨δ,_,b⟩ := moving_chess k h r
  filter_upwards [b ε q] with o e f z
  exact remove_power (blocks_pos δ o) (e f z)
    (terminal_cell (beta_pos o).le k r (blocks_pos δ o) _)

end Unpaired

end YMCS.Marked.Shell
end
