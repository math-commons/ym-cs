import CloverShellSmoothTelescope
/-! Any fixed positive stride and any fixed intercept determine the limit of an asymptotically polynomial sequence. -/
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

lemma flat_stride (e : Flat F (h+1) H) (m : ℕ) : Flat F h (fun q => diff m (H q)) := by
  induction m with
  | zero =>
    intro j
    have w (q : ι) : diff 0 (H q) = fun _ => 0 := by funext t; simp [diff]
    simp only [w]
    cases h with
    | zero => simp [variation]; exact tendsto_const_nhds
    | succ l => simp [variation_const]; exact tendsto_const_nhds
  | succ m ih =>
    intro j
    have b := (ih j).add (flat_step e (j+m))
    rw [add_zero] at b
    refine b.congr fun q => ?_
    dsimp only
    have w : diff (m+1) (H q) = fun t => diff m (H q) t + diff 1 (H q) (t+m) := by
      funext t
      unfold diff
      ring
    rw [w,variation_add _ _ _ (diff m (H q)) (fun t => diff 1 (H q) (t+m)),
      ← variation_offset]

theorem stride_recovery (e : Flat F h H) (b : 0 < m) (r : ℕ)
    (v : ∀ j, Tendsto (fun q => H q (m*j+r)) F (𝓝 z)) :
    ∀ j, Tendsto (fun q => H q j) F (𝓝 z) := by
  induction h generalizing H z with
  | zero =>
    intro j
    have a := ((e j).sub (e r)).add (v 0)
    simpa [variation] using a
  | succ h ih =>
    have t := ih (flat_stride e m) (z:=0) (by
      intro j
      have u := (v j).sub (v (j+1))
      rw [sub_self,show m*(j+1)+r=m*j+r+m by ring] at u
      exact u)
    have a := closed_period e b t
    intro j
    have g := ((telescope_zero a 0 j).sub (telescope_zero a 0 r)).neg.add (v 0)
    simp only [zero_add,mul_zero,sub_zero,neg_zero] at g
    refine g.congr fun q => ?_
    ring
end Unpaired

end YMCS.Marked.Shell
end
