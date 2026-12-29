import SignedFiveThinLine
/-! One extra power per additional slice suffices however many extra sites occur. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {R E : Finset ι}

theorem patch_pay [DecidableEq ι] (p : Fund k q) (d : Affordable k q)
    (e : PatchEchoes k l c (w*(j+3)) m (j+1) q)
    (y : 0 < w) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (h : ∀ i ∈ R, block (w-1) 2 (u i)) (g : ∀ i ∈ S, PatchSignal w m t (u i))
    (a : 4*(w*R.card) ≤ lengthT q) :
    Payable q k j w R (temporary p.1 (j+1) w S u) := by
  intro A a₀ x o B z r₀ s₀
  have f := fits_line y s₀ (fun i l => temporary_block p.1 (j+1) w S u i (h i (a₀ l)))
  have u₀ := Nat.mul_le_mul_left w (card_le_card a₀)
  have b₀ : B-1+1 = w*A.card := (Nat.sub_add_cancel z).trans r₀
  have m₀ : 4*(B-1+1) ≤ lengthT q := by omega
  rw [← b₀]
  rcases le_total ((j+3)*(A ∩ S).card) A.card with z₀|z₀
  · exact plain_bill p d f m₀ (fun U => by rw [b₀]; exact thin_line _ _ _ _ _ _ z₀ U)
  have g₀ : ∀ i ∈ A ∩ S, PatchSignal w m t (temporary p.1 (j+1) w S u i) := by
    intro i h₀
    have w₀ := (mem_inter.mp h₀).2
    rw [temporary,if_pos w₀]
    exact g i w₀
  apply pay_patch p e f m₀ v
  exact o.patch_dense inter_subset_left y g₀
    (fun i h₀ => by rw [Nat.sub_add_cancel z]; exact s₀ i (mem_inter.mp h₀).1)
    (by rw [b₀,mul_assoc]; exact Nat.mul_le_mul_left _ z₀) _

end YMCS.Marked.Shell.LocalPhase
end
