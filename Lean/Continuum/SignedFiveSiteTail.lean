import SignedFiveSiteTest
import SignedFiveSiteDepth
/-! Finish the finite sieve with the pure comparison and the original normalization. -/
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

lemma site_charge (q : Mesh 1) (k : ℤ) (u : Site q.sides → Probe)
    (A B : Finset (Site q.sides)) :
    ‖manyAt q k u A B‖ ≤ costOn q k (siteLine A u) := by
  refine (gate_cost (density_integrable _ _) A B).trans_eq ?_
  simp only [costOn,eventCost,hit_line]
  rfl

theorem site_truncated (a : SiteOrders k l c w j d q)
    (b : SiteOrders 0 l c w (2*(j+1)) d q) (z : q.a^d*Real.exp (logPrice q k) ≤ 1)
    (p : 0 < d) (u : Site q.sides → Probe) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (g : ∀ x, Signal w t (u x)) :
    Truncated (manyAt q k u) d 1 (q.a^j) := by
  refine ⟨zero_le_one,(pow_pos q.pos _).le,sieve_split (density_integrable _ _),?_,?_⟩
  · intro A e w₀
    rw [one_mul,reading_free]
    exact a _ _ v g _ e w₀
  intro A B y _
  have i := b _ _ v g A (card_pos.mp (by omega)) y.le
  rw [y,show (q.a^(2*(j+1)))^d = ((q.a^(j+1))^d)^2 by
    rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring] at i
  have l₀ := q.pos
  refine (site_charge q k u A B).trans ((final_charge k q _ (by positivity) i).trans ?_)
  rw [pow_succ,mul_pow,mul_assoc,one_mul]
  exact mul_le_of_le_one_right (by positivity) z

end YMCS.Marked.Shell.LocalPhase
end
