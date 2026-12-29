import SignedFivePatchTruncate
/-! At very high order the full variation is already covered by the extra-site factor. -/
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

lemma unit_accompanied (q : Mesh 1) (k : ℤ) (u v : Site q.sides → Probe)
    (E S : Finset (Site q.sides)) :
    ‖accompanied q k u v E ∅ S‖ ≤ Real.exp (logPrice q k) := by
  refine (accompanied_cost q k u v E ∅ S).trans ?_
  refine le_trans ?_ (full_variation q k)
  unfold costOn eventCost
  simp only [query,siteLine,line,prod_empty,mul_one]
  exact le_rfl

lemma blocks_grow (L : Period) (p : 0 < δ) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, j ≤ blocks δ q := by
  have x := (spacing L).const_mul (j:ℝ)
  rw [mul_zero] at x
  filter_upwards [x.eventually (gt_mem_nhds p)] with q u
  exact Nat.cast_le.mp (((le_div_iff₀ q.pos).mpr u.le).trans (blocks_lower δ q))

lemma large_charge (a : q.a ≤ 1/2) (v : 0 < w) (b : j+1 ≤ d)
    (e : d ≤ n) (p : q.a^d * Real.exp (logPrice q k) ≤ 1) :
    2*Real.exp (logPrice q k) ≤ surcharge q w n * q.a^(j+1) := by
  have l₀ := q.pos
  rw [surcharge,le_inv_mul_iff₀ (by positivity)]
  have m₀ : j+1+1+d ≤ 4*w*n := by
    have y := Nat.le_mul_of_pos_left n v
    rw [Nat.mul_assoc]
    omega
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one l₀.le (by linarith) m₀) (by positivity)).trans ?_
  rw [pow_add,pow_succ _ (j+1),
    show q.a^(j+1)*q.a*q.a^d*(2*Real.exp (logPrice q k)) =
      q.a^(j+1)*((2*q.a)*(q.a^d*Real.exp (logPrice q k))) by ring]
  exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (by linarith) (by positivity) p)

end YMCS.Marked.Shell.LocalPhase
end
