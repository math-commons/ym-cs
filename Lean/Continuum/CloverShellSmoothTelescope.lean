import CloverShellSmoothSpotCounts
/-! Recover a unit difference from the difference across a fixed number of steps when adjacent differences agree asymptotically. -/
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

lemma telescope_zero (v : ∀ j, Tendsto (fun q => H q j - H q (j+1)) F (𝓝 0)) (j m : ℕ) :
    Tendsto (fun q => H q j - H q (j+m)) F (𝓝 0) := by
  induction m with
  | zero => simp; exact tendsto_const_nhds
  | succ m ih =>
    have a := ih.add (v (j+m))
    simpa only [zero_add,sub_add_sub_cancel,Nat.add_assoc] using a

lemma telescope_average (v : ∀ j, Tendsto (fun q => diff 1 (H q) j - diff 1 (H q) (j+1)) F (𝓝 0))
    (j m : ℕ) :
    Tendsto (fun q => (m:ℂ)*diff 1 (H q) j - diff m (H q) j) F (𝓝 0) := by
  induction m with
  | zero => simp [diff]; exact tendsto_const_nhds
  | succ m ih =>
    have a := ih.add (telescope_zero (H:=fun q => diff 1 (H q)) v j m)
    rw [zero_add] at a
    refine a.congr fun q => ?_
    simp only [diff,Nat.cast_succ,Nat.add_assoc]
    ring

theorem closed_period (e : Flat F h H) (b : 0 < m)
    (v : ∀ j, Tendsto (fun q => diff m (H q) j) F (𝓝 0)) :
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
      simp only [diff,show j+1+m=j+m+1 by omega]
      ring)
    intro j
    have g := ((telescope_average a j m).add (v j)).div_const (m:ℂ)
    rw [add_zero,zero_div] at g
    refine g.congr fun q => ?_
    rw [sub_add_cancel,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr b.ne')]
    rfl
end Unpaired

end YMCS.Marked.Shell
end
