import SignedFiveReserveCost
import SignedFiveEchoRate
/-! Make each occupied probe an operator estimate at all sufficiently large approximation degrees. -/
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

variable {P : Mesh 1 → Prop} {K : ℝ}

variable {α : Type} [Fintype α] {w : ℕ} {u : α → Index}

open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def jointAtOrder (k : ℤ) (q : Mesh 1) (z : ℕ) (Y : Heat) (V : ℕ → Probe → Mat Y.J) :=
  JointRead (beta 1 q.a) k.natAbs z (lengthA q) (lengthB q) Y V

def Billed (k : ℤ) (q : Mesh 1) (j r : ℕ) (f : Probe) :=
  ∀ᶠ z : ℕ in atTop, ∀ (Y : Heat) (V : ℕ → Probe → Mat Y.J), jointAtOrder k q z Y V →
    ‖V r f‖ ≤ (perSlice k q j)^(r+1)

lemma joint_dim {z : ℕ} {Y : Heat} {V : ℕ → Probe → Mat Y.J} (e : jointAtOrder k q z Y V) :
    Nonempty Y.J := by
  apply heat_nonempty
  have u := e.2.1 1 one_pos
  rw [pow_one] at u
  rw [u,Complex.ofReal_re]
  exact signed_pos (beta_pos q).le _ _ _

theorem prepay (p : Fund k q) (b : block r 2 f) (h : 0 < i) (e : FitTime q (span r i))
    (v : readout (beta 1 q.a) k (echoShape q r i) (expand r 2 i f) ≤ (q.a^(j+1))^(span r i)) :
    Billed k q j r f := by
  have a := lt_of_le_of_lt (mul_le_mul_of_nonneg_right v (temp_pos k q (span r i)).le)
    (p.slack j (by unfold span; positivity) e)
  filter_upwards [(raw_norm_limit (beta_pos q).le k (echoShape q r i)
    (expand r 2 i f)).eventually (gt_mem_nhds a)] with z u Y V e₀
  haveI := joint_dim e₀
  apply le_of_pow_le_pow_left₀ (by omega : 2*i ≠ 0)
    (pow_pos (per_slice_pos k q j) _).le
  rw [← pow_mul,Nat.mul_comm (r+1)]
  refine (sewn_op (V r f) i).trans ?_
  rw [(e₀.2.2 r f b).2 i h]
  exact (Complex.re_le_norm _).trans u.le

end YMCS.Marked.Shell.LocalPhase
end
