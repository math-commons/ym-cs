import SignedFiveLocatedHigh
import SignedFiveThroughDepth
/-! Absolute suppression on a prescribed set of failures, including arbitrary periodic seams. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

def costOn (q : Mesh 1) (k : ℤ) (f : Probe) :=
  MarkFlow.eventCost (query q.sides f) (density (beta 1 q.a) k) /
    ‖Z q.sides (beta 1 q.a) k‖

lemma reading_cost (q : Mesh 1) (k : ℤ) (f : Probe) :
    readout (beta 1 q.a) k q.sides f ≤ costOn q k f := by
  rw [readout,Torus.expectation,norm_div]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans_eq ?_)
    (norm_nonneg _)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.pos _)]
  rfl

theorem full_price (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (η : ℝ) (e₀ : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ d : ℕ, 0 < d → blocks δ q = d → ∀ S : Finset (Site q.sides), colours*d ≤ S.card →
        ∀ (f : Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
          forcesAt S f t → costOn q k f ≤ (q.a^j)^d := by
  obtain ⟨D₀,u₀,v⟩ := all_orders 0 h 0 p y
  let δ := min D₀ η
  have u : 0 < δ := lt_min u₀ e₀
  refine ⟨δ,u,min_le_right _ _,fun j => ?_⟩
  filter_upwards [v (2*(j+1)),all_fit h (fit_fixed L 11),debt_paid k h u]
    with q b g z d a e S h₀ f t y₀ w
  subst d
  have l₀ := q.pos
  have r₀ := pure_sites (b.down (blocks_inc (min_le_left _ _) q)) g a y₀ h₀ w
  rw [show (q.a^(2*(j+1)))^(blocks δ q) = ((q.a^(j+1))^(blocks δ q))^2 by
    rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring] at r₀
  refine (final_charge k q f (by positivity) r₀).trans ?_
  rw [pow_succ,mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) z

end YMCS.Marked.Shell.LocalPhase
end
