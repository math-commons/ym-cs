import SignedFiveStartDensity
import SignedFiveMildPrice
/-! The patch estimate proves the initial signed stability bound. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

def initialFee (r n j : ℕ) := bufferFee (2*r+1+1) n j

lemma start_shield {l : ℝ}
    (b : Responds N q k (2*r+1+1) (2*r+1) (quietPower (2*r+1+1) n j)
      l (c/divisor (2*r+1)))
    (a : q.a ≤ 1/4) (p : 0 < t) (u : ∀ i, 2*r+1+1 ≤ (N i).val)
    (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (m₀ : S.card ≤ n) (y : ∀ i ∈ S, block (2*r+1) 2 (f i)) :
    Protected q k r t (initialFee r n j) j (inserted S f) := by
  intro E Y g
  have h := b _ _ (place_inj N r) (mildAlarms g) (overrides g) _
    (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right v (divisor_pos _).le)
    (g.alarms_at p u) (fun i => mask_local (g.loc i).boxed 0 2) S f y E (univ \ E)
  have d : q.a ≤ 1 := by linarith
  rw [inspect_start,← mild_response g]
  by_cases e : E = ∅
  · subst E
    rw [card_empty,charge_one,one_mul]
    exact h.1.trans ((mul_le_mul_of_nonneg_right (charge_mono d m₀)
      (pow_pos q.pos _).le).trans_eq (quiet_credit q (2*r+1+1) n j))
  exact h.2.trans ((mul_le_mul_of_nonneg_left (charge_mono d (Nat.add_le_add_right m₀ _))
    (by norm_num)).trans (buffer_bound a (card_pos.mpr (nonempty_iff_ne_empty.mpr e)) _ _ _))

end YMCS.Marked.Shell.LocalPhase
end
