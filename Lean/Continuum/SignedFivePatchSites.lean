import SignedFivePatchRefund
/-! Both empty and nonempty lists of failures, allowing an arbitrary number of additional sites. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

theorem patch_sites (p : Fund k q) (d : Affordable k q)
    (e : PatchEchoes k l c (w*(j+1+3)) m (j+1+1) q)
    (y : 0 < w) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (S R : Finset (Site q.sides)) (u : Site q.sides → Probe)
    (h : ∀ i ∈ R, block (w-1) 2 (u i)) (g : ∀ i ∈ S, PatchSignal w m t (u i))
    (a : 4*(w*R.card) ≤ lengthT q) (s : S ⊆ R) :
    ‖Torus.expectation (beta 1 q.a) k (fun U => (siteProd R u U:ℂ))‖ ≤
      surcharge q w (R \ S).card * (q.a^j)^S.card := by
  rcases R.eq_empty_or_nonempty with e₀|z
  · subst R
    have g₀ : S = ∅ := Subset.antisymm s (empty_subset _)
    simp only [g₀,Torus.expectation,siteProd,prod_empty,Complex.ofReal_one,mul_one,
      empty_sdiff,card_empty,pow_zero,surcharge,mul_zero,inv_one]
    rw [show (∫ U : Field q.sides, density (beta 1 q.a) k U ∂prior q.sides) =
      Z q.sides (beta 1 q.a) k from rfl,div_self (grid_nz k q),norm_one]
  have n := card_pos.mpr z
  have b₀ := Nat.mul_pos y n
  obtain ⟨i,h₀,u₀⟩ := clock_origin R (w:=w) (by change w*R.card < lengthT q; omega)
  have t₀ := patch_pay p d e y v h g a
  have l₀ := line_full y t₀ p n (by omega) (clock_in q R h₀) u₀
  rw [← clock_read _ _ _ _ h₀,temporary_read] at l₀
  exact le_of_mul_le_mul_left (l₀.trans (patch_refund p.1 s y j)) (by have := q.pos; positivity)

end YMCS.Marked.Shell.LocalPhase
end
