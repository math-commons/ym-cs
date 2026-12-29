import SignedFiveGateRead
import SignedFiveDebt
import SignedFiveSieveClose
/-! Each credit factor is used only on a branch that reaches maximal depth. -/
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

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

variable {X₀ : ι → Comparison.Test N} {T : Field N → ℂ} {Z₀ : ℂ}

lemma close_last (k : ℤ) (q : Mesh 1) (A B : Finset ι)
    (u : readout (beta 1 q.a) 0 q.sides (cluster (radius r) x u₀ A) ≤
      (q.a^(2*(j+1)))^A.card)
    (p : q.a^A.card * exp (logPrice q k) ≤ 1) :
    ‖cellLaw q k r x u₀ A B‖ ≤ (q.a^j)^A.card := by
  have g := q.pos
  have e : (q.a^(2*(j+1)))^A.card = ((q.a^(j+1))^A.card)^2 := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  rw [e] at u
  have v := final_charge k q _ (by positivity : 0 ≤ (q.a^(j+1))^A.card) u
  refine (gate_cost (density_integrable _ _) A B).trans ?_
  rw [hit_eq]
  refine v.trans ?_
  rw [pow_succ,mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) p

theorem apply_sieve (g : Orders k r c l j d q) (h : Orders 0 r c l (2*(j+1)) d q)
    (y : q.a^d*exp (logPrice q k) ≤ 1) (p : 0 < d)
    (u : c * MarkFlow.radius (beta 1 q.a/l) ≤ t) (e : Certified q.sides r t x u₀) :
    Truncated (cellLaw q k r x u₀) d 1 (q.a^j) := by
  refine ⟨zero_le_one,(pow_pos q.pos _).le,sieve_split (density_integrable _ _),?_,?_⟩
  · intro A a z
    rw [one_mul,cell_free]
    exact g _ _ _ _ u e _ a z
  intro A B z _
  rw [one_mul,← z]
  have v := h _ _ _ _ u e A (card_pos.mp (by omega)) z.le
  rw [← z] at y
  exact close_last k q A B v y

end YMCS.Marked.Shell.LocalPhase
end
