import CloverShellSmoothFlat
/-! General odd-node interpolation for any finite order of vanishing difference. -/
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

lemma flat_double (e : Flat F (h+1) H) : Flat F h (fun q => diff 2 (H q)) := by
  intro j
  have a := flat_step e
  have b := (a j).add (a (j+1))
  rw [add_zero] at b
  refine b.congr fun q => ?_
  have w : diff 2 (H q) = fun t => diff 1 (H q) t + diff 1 (H q) (t+1) := by
    funext t
    unfold diff
    ring
  dsimp only
  rw [w,variation_add _ _ _ (diff 1 (H q)) (fun t => diff 1 (H q) (t+1)),
    ← variation_offset]

theorem odd_recovery (e : Flat F h H)
    (v : ∀ j, Tendsto (fun q => H q (2*j+1)) F (𝓝 z)) :
    ∀ j, Tendsto (fun q => H q j) F (𝓝 z) := by
  induction h generalizing H z with
  | zero =>
    intro j
    have a := ((e j).sub (e 1)).add (v 0)
    simpa [variation] using a
  | succ h ih =>
    have t := ih (flat_double e) (z:=0) (by
      intro j
      have u := (v j).sub (v (j+1))
      rw [sub_self,show 2*(j+1)+1=2*j+1+2 by omega] at u
      exact u)
    have b := flat_period e t
    intro j
    rcases Nat.even_or_odd j with ⟨i,rfl⟩|⟨i,rfl⟩
    · have a := (b (2*i)).add (v i)
      simpa only [zero_add,sub_add_cancel,two_mul] using a
    exact v i
end Unpaired

end YMCS.Marked.Shell
end
