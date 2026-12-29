import CloverShellStationPrefix
/-! A prescribed stationary domain may replace the core at one coupling without modifying any other layer. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Slice.Continuation
namespace MarkFlow
variable {N M : Shape} {l : ℕ+} {F B : ℝ} {win : Window l M}
lemma window_covers (h : Includes win F) :
    Forest.Covers win.cut (Forest.exterior (Torus.Cells.fine l M) (radius F))
      (Forest.exterior M (radius F)) (radius F) := by
  intro U V e
  rcases core.keep l M F win.cut U V e with a|a
  · left
    exact h U V (a.trans_ne one_ne_zero)
  exact Or.inr a

def Protection.swap (rule : Protection) (h : Includes win F) : Protection where
  impose l₁ M₁ G c := if e : l₁ = l ∧ M₁ = M ∧ G = F then
    cast (congrArg₂ Cut e.1.symm e.2.1.symm) win.cut else rule.impose l₁ M₁ G c
  keep := by
    intro l₁ M₁ G c
    by_cases z : l₁ = l ∧ M₁ = M ∧ G = F
    · obtain ⟨rfl,rfl,rfl⟩ := z
      simpa using window_covers h
    simpa only [dif_neg z] using rule.keep l₁ M₁ G c

lemma Protection.here (rule : Protection) (h : Includes win F) (c : Cut l M) :
    (rule.swap h).impose l M F c = win.cut := by
  simp [Protection.swap]

lemma Protection.earlier (rule : Protection) (h : Includes win F)
    (e : F < B) (z : 0 < B) {M' : Shape} (a : Channel N M') :
    a.protectedBy (rule.swap h) B = a.protectedBy rule B := by
  induction a generalizing B with
  | stay => rfl
  | @step l₁ M₁ s a c hs ih =>
    have u : B ≤ l₁.val*B := le_mul_of_one_le_left z.le
      (by exact_mod_cast l₁.pos : (1:ℝ) ≤ l₁.val)
    rw [Channel.protectedBy,Channel.protectedBy,ih (e.trans_le u) (z.trans_le u)]
    simp [Protection.swap,e.ne']

end MarkFlow

end YMCS.Marked.Shell
end
