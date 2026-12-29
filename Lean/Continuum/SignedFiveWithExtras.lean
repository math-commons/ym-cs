import SignedFivePartPay
import SignedFiveRefund
/-! Sparse-event estimates with a fixed number of arbitrary extra probes. -/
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

theorem partial_sites (p : Fund k q) (d : Affordable k q)
    (e : Echoes k l c (w*(m+1)) (j+3*m+1+1) q)
    (y : 0 < w) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (S R : Finset (Site q.sides)) (u : Site q.sides → Probe)
    (h : ∀ i ∈ R, block (w-1) 2 (u i)) (g : ∀ i ∈ S, Signal w t (u i))
    (b : (R \ S).card ≤ m) (a : 4*(w*R.card) ≤ lengthT q) (s : S ⊆ R) (z : S.Nonempty) :
    ‖Torus.expectation (beta 1 q.a) k (fun U => (siteProd R u U:ℂ))‖ ≤ (q.a^j)^S.card := by
  have n := card_pos.mpr (z.mono s)
  have b₀ := Nat.mul_pos y n
  obtain ⟨i,h₀,u₀⟩ := clock_origin R (w:=w) (by change w*R.card < lengthT q; omega)
  have t₀ := part_pay p d e y v h g b a
  have l₀ := line_full y t₀ p n (by omega) (clock_in q R h₀) u₀
  rw [← clock_read _ _ _ _ h₀,temporary_read] at l₀
  exact le_of_mul_le_mul_left (l₀.trans (refund p.1 s z b y j)) (by have := q.pos; positivity)

end YMCS.Marked.Shell.LocalPhase
end
