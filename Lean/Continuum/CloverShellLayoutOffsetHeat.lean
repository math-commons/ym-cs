import CloverShellLayoutRate
/-! A translated clover ramp forces the same energy at its own translated site. -/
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

lemma wide_band (g : 0 < β) (p : Label) {σ : ℝ} (a : |σ| ≤ 1) (j n : ℕ) (h : 0 < i) :
    Requires (radius n) i (j/(2*β)) (band β p σ j) := by
  have w : Wide (board (radius n) i) := by
    intro d
    rw [layout_board,board_dim (by positivity)]
    nlinarith [Nat.mul_le_mul_right i (Nat.succ_pos n)]
  refine ⟨pivot _,fun U e => ?_⟩
  have b : (j:ℝ) ≤ σ * (inserted β p (input U)).re := by
    by_contra! q
    exact e (by simp only [band,wedge,max_eq_left (sub_nonpos.mpr q.le),min_eq_right zero_le_one])
  rw [on_field w] at b
  rw [div_le_iff₀' (by positivity)]
  refine b.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans
    ((Complex.abs_re_le_norm _).trans (Y_heat g.le U _ _))

lemma carry_heat (l : Requires r i t f) (a : Index) : Requires r i t (carried a f) := by
  obtain ⟨x,b⟩ := l
  refine ⟨x + locate _ a,fun U y => ?_⟩
  change f.f (travel a (input U)) ≠ 0 at y
  rw [travel_field] at y
  have z := b _ y
  rw [slide_heat] at z
  exact z

theorem lit_pick (g : 0 < β) (p : Label) (h : 0 < i) (a : Choices β) (b : Index) (n : ℕ) :
    lit β n i (carried b (pick β p a)) 1 (heightAt a) := by
  refine ⟨rfl,carry_heat ?_ _⟩
  rcases a with (j|j)|u
  · exact wide_band g _ (by norm_num) _ _ h
  · exact wide_band g _ (by norm_num) _ _ h
  exact ⟨0,fun U _ => by rw [heightAt,zero_div]; exact local_nn _ U⟩

end Unpaired

end YMCS.Marked.Shell
end
