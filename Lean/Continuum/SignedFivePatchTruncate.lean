import SignedFivePatchBase
/-! Use the same positive comparison only at the final order. -/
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

theorem patch_truncated (o : q.a ≤ 1) (a : PatchOrders q k w j d m l c)
    (b : PatchOrders q 0 w (2*(j+1)) d m l c) (z : q.a^d*Real.exp (logPrice q k) ≤ 1)
    (u v : Site q.sides → Probe) (t₀ : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (g : ∀ x, PatchSignal w m t (u x)) (E : Finset (Site q.sides)) (r₀ : E.card ≤ d)
    (h : ∀ i ∈ E, block (w-1) 2 (v i)) :
    Truncated (accompanied q k u v E) d (surcharge q w E.card) (q.a^j) := by
  refine ⟨(charge_pos _ _ _).le,(pow_pos q.pos _).le,sieve_split (inserted_integrable _ _ _ _),?_,?_⟩
  · intro A _ w₀
    exact a u v _ t₀ g E r₀ h _ w₀
  intro A B y _
  have i := patch_raw b u t₀ g A y.le
  rw [y,show (q.a^(2*(j+1)))^d = ((q.a^(j+1))^d)^2 by
    rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring] at i
  have l₀ := q.pos
  refine (accompanied_cost q k u v E A B).trans ((final_charge k q _ (by positivity) i).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (charge_large o _ _))
  rw [pow_succ,mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) z

end YMCS.Marked.Shell.LocalPhase
end
