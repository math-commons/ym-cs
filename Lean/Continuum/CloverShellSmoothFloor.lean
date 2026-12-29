import CloverShellSmoothAdvance
/-! Uniform lower bound over the finitely many denominator values occurring in one finite difference. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

theorem floor_window (k : ℤ) (p : 0 < δ) (t : Reaches L jump D₀) (h : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ j ≤ h,
      D ≤ ‖pay (beta 1 q.a) k (A.len q) (E.len q) (2*blocks δ q) (S.len q + j*jump q)‖ := by
  induction h with
  | zero =>
    obtain ⟨D,u,y⟩ := floor_arm S A E k p t 0
    refine ⟨D,u,?_⟩
    filter_upwards [y] with q b j l
    rwa [Nat.eq_zero_of_le_zero l]
  | succ h ih =>
    obtain ⟨D,u,y⟩ := floor_arm S A E k p t (h+1)
    obtain ⟨C,w,l⟩ := ih
    refine ⟨min C D,lt_min w u,?_⟩
    filter_upwards [l,y] with q b d j e
    rcases Nat.eq_or_lt_of_le e with rfl|v
    · exact (min_le_right _ _).trans d
    exact (min_le_left _ _).trans (b _ (by omega))

theorem long_arm (p : 0 < δ) (h : ℕ) (a : 2*δ*((h:ℝ)+5) < S.size) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      8+(2*blocks δ q+2*blocks δ q*h) ≤ S.len q := by
  have u : (commonArm (h+4) L p).size < S.size := by
    change 2*δ*(((h+4:ℕ):ℝ)+1) < S.size
    push_cast
    linarith
  have v := S.reaches.sub (commonArm (h+4) L p).reaches
  filter_upwards [v.eventually (lt_mem_nhds (sub_pos.mpr u))] with q y
  have z := le_of_mul_le_mul_left (sub_pos.mp y).le q.pos
  change ((span (h+4) (blocks δ q):ℕ):ℝ) ≤ S.len q at z
  have m : span (h+4) (blocks δ q) ≤ S.len q := by exact_mod_cast z
  unfold span at m
  nlinarith [blocks_pos δ q]

end Unpaired

end YMCS.Marked.Shell
end
