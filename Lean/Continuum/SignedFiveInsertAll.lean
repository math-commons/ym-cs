import SignedFiveInsertTail
/-! The full signed union estimate with arbitrary bounded site weights. -/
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

theorem all_weighted (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (e : 0 < w) (j m : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (u v : Site q.sides → Probe) (t : ℝ),
      c*MarkFlow.radius (beta 1 q.a/l) ≤ t → (∀ x, Signal w t (u x)) →
        ∀ E : Finset (Site q.sides), E.card ≤ m → (∀ i ∈ E, block (w-1) 2 (v i)) →
        ∀ S : Finset (Site q.sides),
          ‖accompanied q k u v E ∅ ∅ - accompanied q k u v E ∅ S‖ ≤ q.a^(j+1) := by
  let J := 4+(j+1)
  have w₀ : 0 < w*(m+1) := by positivity
  obtain ⟨δ,a,b⟩ := enough_slots h w₀
  filter_upwards [b,funded_eventually k h,funded_eventually 0 h,
    affordable k h,echoes k h p y w₀ (J+3*m+1+1),echoes 0 h p y e (2*(J+1)+1+1),
    debt_paid k h a,site_rate L] with q d z z₀ d₀ r r₀ u₀ f u v t g s E t₀ v₀ S
  have i : 4*(w*blocks δ q) ≤ lengthT q :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right w (Nat.succ_pos m)))) d
  have l₀ := accompanied_truncated (augment z d₀ r e d) (at_depth i z₀ r₀ e)
    u₀ (blocks_pos _ q) u v g s E t₀ v₀
  have m₀ : (S.card:ℝ) ≤ Forest.count q.sides := by
    unfold Forest.count
    exact_mod_cast card_le_univ S
  obtain ⟨s₀,t₁⟩ := small_cost j z.1 f m₀
  exact (l₀.remove (blocks_pos _ q) S s₀).trans t₁

end YMCS.Marked.Shell.LocalPhase
end
