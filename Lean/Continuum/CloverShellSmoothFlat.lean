import CloverShellSmoothVanishing
/-! For an asymptotically two-periodic family, vanishing of one higher difference rules out all residual oscillation. -/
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
variable {H : ι → ℕ → ℂ} {h : ℕ} {z : ℂ}

def Flat (F : Filter ι) (h : ℕ) (H : ι → ℕ → ℂ) :=
  ∀ j, Tendsto (fun q => variation 1 (H q) h j) F (𝓝 0)

lemma flat_step (v : Flat F (h+1) H) : Flat F h (fun q => diff 1 (H q)) := by
  intro j
  simp only [← variation_step]
  exact v j

theorem flat_period (e : Flat F h H)
    (v : ∀ j, Tendsto (fun q => H q j - H q (j+2)) F (𝓝 0)) :
    ∀ j, Tendsto (fun q => H q j - H q (j+1)) F (𝓝 0) := by
  induction h generalizing H with
  | zero =>
    intro j
    simpa [variation] using (e j).sub (e (j+1))
  | succ h ih =>
    have a := ih (flat_step e) (by
      intro j
      have t := (v j).sub (v (j+1))
      rw [sub_zero] at t
      refine t.congr fun q => ?_
      unfold diff
      ring)
    intro j
    have b := ((a j).add (v j)).div_const 2
    rw [add_zero,zero_div] at b
    refine b.congr fun q => ?_
    unfold diff
    ring
end Unpaired

end YMCS.Marked.Shell
end
