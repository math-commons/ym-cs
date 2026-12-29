import CloverShellRotorStencil
/-! Freeze the distant links at the stationary center without changing the insertion. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

def freeze (t : ℝ) (y : Site (fine l M)) (x : Modes l M) : Field (fine l M) :=
  fun e => if dist (locate e.1) (locate y) ≤ 3 then moved W t x e else U e

lemma freeze_mark (B : ℝ) (y : Site (fine l M)) (a : Label) (x : Modes l M) :
    Torus.Y (l.val*B) (freeze W (√B)⁻¹ y x) y a = observable W B y a x :=
  tensor_local (fun _ _ h => if_pos h) _ _

variable [LinearOrder (Free l M)]

lemma frozen_link (h : SourceControl W k B ε c K r) (z : 0 < K)
    (u : Lip r v) (p : Real.exp (r*3) * v y ≤ b) (e : Edge l M) :
    WordMotion (balls l M (B^ε)) (atFree v) b (16*sizeAt K ε B) 1
      (fun x => freeze W (√B)⁻¹ y x e) (U e) := by
  have a := h.center.pos
  have d : 0 < sizeAt K ε B := by unfold sizeAt; positivity
  rw [WordMotion,one_mul]
  by_cases i : dist (locate e.1) (locate y) ≤ 3
  · simp only [freeze,if_pos i]
    have s : v e.1 ≤ b := (u.2 y _).trans ((mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left i h.rate.le)) (u.1 y)).trans p)
    exact weighted_link W (by positivity) u s h.rate.le h.input d
      (by linarith only [h.center.law.2.2.1])
  intro i₁ i₂
  simp only [freeze,if_neg i,sub_self,Matrix.zero_apply]
  exact LocPrice.constant _ _ _ _ (by rw [norm_zero]; positivity)

end
end YMCS.Torus.Vacuum.Comparison
