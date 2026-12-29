import CloverShellSmoothEmpty
/-! A finite interval of difference estimates. All offsets are integer multiples of the chosen spacing. -/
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
variable {U V : ℕ → ℂ} {α K : ℝ}

def Window (d s h : ℕ) (α C : ℝ) (U : ℕ → ℂ) :=
  ∀ j k, j+k ≤ h → ‖variation d U j (s+k*d)‖ ≤ C*α^j

def diff (d : ℕ) (U : ℕ → ℂ) := fun j => U j - U (j+d)
def shiftBy (d : ℕ) (U : ℕ → ℂ) := fun j => U (j+d)

lemma Window.zero (v : Window d s h α C U) : ‖U s‖ ≤ C := by
  simpa [variation] using v 0 0 (by omega)

lemma Window.high (v : Window d s h α C U) : ‖variation d U h s‖ ≤ C*α^h := by
  simpa only [Nat.zero_mul,Nat.add_zero] using v h 0 (by omega)

lemma Window.lower (v : Window d s (h+1) α C U) : Window d s h α C U :=
  fun j k a => v j k (by omega)

lemma Window.next (v : Window d s (h+1) α C U) : Window d (s+d) h α C U := by
  intro j k a
  simpa only [Nat.add_mul,one_mul,Nat.add_assoc,Nat.add_comm d] using v j (k+1) (by omega)

lemma Window.shift (v : Window d s (h+1) α C U) : Window d s h α C (shiftBy d U) := by
  intro j k a
  unfold shiftBy
  rw [← variation_offset,show s+k*d+d=s+d+k*d by omega]
  exact v.next j k a

lemma Window.deriv (v : Window d s (h+1) α C U) : Window d s h α (C*α) (diff d U) := by
  intro j k a
  unfold diff
  rw [variation_sub d j _ U (fun t => U (t+d)),← variation_offset]
  exact (v (j+1) k (by omega)).trans_eq (by ring)

end Unpaired

end YMCS.Marked.Shell
end
