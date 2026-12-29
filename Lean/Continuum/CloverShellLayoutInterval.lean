import CloverShellLayoutRoot
/-! Exponential control on a clover insertion as a normalized transfer operator. All four period lengths stay explicit. -/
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

def stripCap (β : ℝ) (k : ℤ) (i m d : ℕ) (B : ℝ) :=
  ∀ (p : Label) (σ : ℝ), |σ| ≤ 1 → ∀ j : ℕ,
    readout β k (dim (span 7 i) m d) (expand 7 2 i (band β p σ j)) *
      Real.exp (penalty β k (2*i) (span 7 i) m d) < Real.exp (B - j/32)^(2*i)

theorem interval_cost (g : 0 < β) (k : ℤ) (h : 0 < i)
    (hm : span 7 i ≤ m) (hd : span 7 i ≤ d) (b : 0 ≤ B)
    (q : tiltedCube β C (4*i) (Torus.gauge β)) (l : Real.log β ≤ (i:ℝ)^3)
    (p₁ : penalty β k m (span 7 i) (span 7 i) (span 7 i) ≤ B)
    (p₂ : penalty β k d (span 7 i) m (span 7 i) ≤ B)
    (p₃ : penalty β k (2*i) (span 7 i) m d ≤ B) :
    stripCap β k i m d (512*tariff k + 8*C + 1 + (3*B+1)) := by
  intro p σ a j
  have z := stack_to_board g.le k h (band_block β p σ j) hm hd
  have y := terminal_hot g.le k h q l (band_hot g p a j h)
  rw [show β*((j:ℝ)/(2*β))/16 = j/32 by field_simp; ring] at y
  have u := price_root (w:=2*i) (by exact_mod_cast (show 1 ≤ 2*i by omega))
    b p₁ p₂ p₃ (z.trans (mul_le_mul_of_nonneg_right y (Real.exp_pos _).le))
  rw [show 512*tariff k+8*C+1+(3*B+1)-j/32 =
      512*tariff k+8*C+1-j/32+(3*B+1) by ring]
  exact u

end Unpaired

end YMCS.Marked.Shell
end
