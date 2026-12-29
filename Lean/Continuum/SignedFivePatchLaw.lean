import SignedFiveManyExtras
/-! The full union and the all-pass value, with a uniform factor for any number of insertions. -/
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

def PatchLaw (q : Mesh 1) (k : ℤ) (w m j : ℕ) (l c : ℝ) :=
  ∀ (u v : Site q.sides → Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
    (∀ x, PatchSignal w m t (u x)) → ∀ E : Finset (Site q.sides),
      (∀ i ∈ E, block (w-1) 2 (v i)) → ∀ S : Finset (Site q.sides),
        ‖accompanied q k u v E ∅ ∅ - accompanied q k u v E ∅ S‖ ≤
          surcharge q w E.card * q.a^(j+1) ∧
        ‖accompanied q k u v E ∅ S‖ ≤ 2*surcharge q w E.card

lemma patch_law (a : PatchOrders q k w (4+(j+1)) d m l c)
    (b : PatchOrders q 0 w (2*(4+(j+1)+1)) d m l c) (z : q.a^d*Real.exp (logPrice q k) ≤ 1)
    (e : q.a ≤ 1/2) (i : 2*Forest.count q.sides*q.a^4 ≤ 1) (y : 0 < w) (g : j+1 ≤ d) :
    PatchLaw q k w m j l c := by
  intro u v t t₀ h E h₀ S
  have l₀ := (charge_pos q w E.card).le
  have o : q.a ≤ 1 := by linarith
  have p : surcharge q w E.card * q.a^(j+1) ≤ surcharge q w E.card :=
    mul_le_of_le_one_right l₀ (pow_le_one₀ q.pos.le o)
  rcases le_total E.card d with x|x
  · have s := patch_truncated o a b z u v t₀ h E x h₀
    have m₀ : (S.card:ℝ) ≤ Forest.count q.sides := by
      unfold Forest.count
      exact_mod_cast card_le_univ S
    obtain ⟨r₀,t₁⟩ := small_cost j o i m₀
    have z₀ := s.remove (by omega) S r₀
    have u₀ := a u v t t₀ h E x h₀ ∅ (by simp)
    rw [card_empty,pow_zero,mul_one] at u₀
    have t₂ := z₀.trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left t₁ l₀))
    refine ⟨t₂,?_⟩
    rw [norm_sub_rev] at t₂
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (t₂.trans p) u₀).trans_eq (two_mul _).symm)
  have u₀ := large_charge e y g x z
  have y₀ := unit_accompanied q k u v E S
  constructor
  · rw [two_mul] at u₀
    exact (norm_sub_le _ _).trans ((add_le_add (unit_accompanied q k u v E ∅) y₀).trans u₀)
  linarith only [y₀,u₀,p,l₀]

end YMCS.Marked.Shell.LocalPhase
end
