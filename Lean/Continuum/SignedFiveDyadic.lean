import SignedFivePanelDepth
/-! A fixed family of reciprocal reference counts, with each refinement halving the spacing. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

def ladderCount (d : ℕ) : ℕ := 2^(d+1)
def ladderIndex (q : Mesh 1) := Nat.log 2 q.ref.val

lemma ladder_ge (d : ℕ) : 2 ≤ ladderCount d := by
  rw [ladderCount,pow_succ]
  have y := one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=d)
  omega

def ladderUnit (d : ℕ) : Mesh 1 where
  a := (ladderCount d : ℝ)⁻¹
  pos := by
    have v : 0 < ladderCount d := lt_of_lt_of_le (by decide) (ladder_ge d)
    positivity
  sides := fun _ => ⟨ladderCount d,lt_of_lt_of_le (by decide) (ladder_ge d)⟩
  counts := fun _ => ladder_ge d
  ref := ⟨ladderCount d,lt_of_lt_of_le (by decide) (ladder_ge d)⟩
  ref_count := ladder_ge d
  nearest := by
    have e : 0 < ladderCount d := lt_of_lt_of_le (by decide) (ladder_ge d)
    change |(ladderCount d:ℝ)⁻¹ * (ladderCount d:ℝ) - 1| ≤ _
    rw [inv_mul_cancel₀ (by positivity),sub_self,abs_zero]
    positivity

lemma ladder_index (q : Mesh 1) :
    q.ref.val < ladderCount (ladderIndex q) ∧ ladderCount (ladderIndex q) ≤ 2*q.ref.val := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) _,?_⟩
  rw [ladderCount,pow_succ',ladderIndex]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ q.ref.pos.ne')

lemma ladder_index_tends (L : Period) :
    Tendsto ladderIndex (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun d => ?_
  filter_upwards [(ref_infty L).eventually (eventually_ge_atTop ((2:ℝ)^d))] with q e
  apply Nat.le_log_of_pow_le (by decide)
  unfold scaleCount at e
  exact_mod_cast e

end YMCS.Marked.Shell.LocalPhase
end
