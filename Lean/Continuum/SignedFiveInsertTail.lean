import SignedFiveInsertSite
/-! At terminal depth drop the insertions by the pointwise unit bound and use the pure comparison. -/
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

lemma accompanied_cost (q : Mesh 1) (k : ℤ) (u v : Site q.sides → Probe)
    (E S B : Finset (Site q.sides)) :
    ‖accompanied q k u v E S B‖ ≤ costOn q k (siteLine S u) := by
  have i := inserted_integrable (beta 1 q.a) k E v
  refine (gate_cost i S B).trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  refine integral_mono ((hit (examine u) S).weight i.norm)
    ((query _ (siteLine S u)).weight (density_integrable _ _).norm) (fun U => ?_)
  change ‖density (beta 1 q.a) k U * inserted E v U‖ * (hit (examine u) S).w U ≤
    ‖density (beta 1 q.a) k U‖ * (siteLine S u).f (input U)
  rw [norm_mul,← hit_line]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (inserted_small E v U)) ((hit _ _).lo U)

theorem accompanied_truncated (a : Augmented q k w j d m l c)
    (b : SiteOrders 0 l c w (2*(j+1)) d q) (z : q.a^d*Real.exp (logPrice q k) ≤ 1)
    (p : 0 < d) (u v : Site q.sides → Probe) (t₀ : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (g : ∀ x, Signal w t (u x)) (E : Finset (Site q.sides)) (r₀ : E.card ≤ m)
    (h : ∀ i ∈ E, block (w-1) 2 (v i)) :
    Truncated (accompanied q k u v E) d 1 (q.a^j) := by
  refine ⟨zero_le_one,(pow_pos q.pos _).le,sieve_split (inserted_integrable _ _ _ _),?_,?_⟩
  · intro A e w₀
    rw [one_mul,accompanied_value]
    exact a u v _ t₀ g E r₀ h _ e w₀
  intro A B y _
  have i := b _ _ t₀ g A (card_pos.mp (by omega)) y.le
  rw [y,show (q.a^(2*(j+1)))^d = ((q.a^(j+1))^d)^2 by
    rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring] at i
  have l₀ := q.pos
  refine (accompanied_cost q k u v E A B).trans ((final_charge k q _ (by positivity) i).trans ?_)
  rw [pow_succ,mul_pow,mul_assoc,one_mul]
  exact mul_le_of_le_one_right (by positivity) z

end YMCS.Marked.Shell.LocalPhase
end
