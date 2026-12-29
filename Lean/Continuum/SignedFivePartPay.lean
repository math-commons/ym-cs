import SignedFiveSubsetDense
/-! Pay every interval by separating those with at least one alarm from those with none. -/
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

theorem part_pay [DecidableEq ι] (p : Fund k q) (d : Affordable k q) (e : Echoes k l c (w*(m+1)) (j+1) q)
    (y : 0 < w) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (h : ∀ i ∈ R, block (w-1) 2 (u i)) (g : ∀ i ∈ S, Signal w t (u i))
    (b : (R \ S).card ≤ m) (a : 4*(w*R.card) ≤ lengthT q) :
    Payable q k j w R (temporary p.1 j w S u) := by
  intro A a₀ x o B z r₀ s₀
  have f := fits_line y s₀ (fun i l => temporary_block p.1 j w S u i (h i (a₀ l)))
  have u₀ := Nat.mul_le_mul_left w (card_le_card a₀)
  have b₀ : B-1+1 = w*A.card := (Nat.sub_add_cancel z).trans r₀
  have m₀ : 4*(B-1+1) ≤ lengthT q := by omega
  rw [← b₀]
  by_cases z₀ : Disjoint A S
  · exact plain_bill p d f m₀ (fun U => by rw [b₀]; exact plain_line _ _ _ _ _ _ _ z₀ U)
  have t₀ : (A ∩ S).Nonempty := not_disjoint_iff_nonempty_inter.mp z₀
  have g₀ : ∀ i ∈ A ∩ S, Signal w t (temporary p.1 j w S u i) := by
    intro i h₀
    have w₀ := (mem_inter.mp h₀).2
    rw [temporary,if_pos w₀]
    exact g i w₀
  apply pay_dense p e f m₀ v
  exact o.part_dense inter_subset_left (by positivity) g₀
    (fun i h₀ => by rw [Nat.sub_add_cancel z]; exact s₀ i (mem_inter.mp h₀).1)
    (b₀.le.trans (part_width b a₀ t₀)) _

end YMCS.Marked.Shell.LocalPhase
end
