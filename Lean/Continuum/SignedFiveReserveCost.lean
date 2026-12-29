import SignedFiveBaseCost
/-! Pay the bounded pressure once per block with a spare spacing power. -/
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

def Fund (k : ℤ) (q : Mesh 1) :=
  q.a ≤ 1 ∧ ∀ s, FitTime q s → q.a*exp (heatCost k q s) < 1

lemma funded_eventually (k : ℤ) (h : L ∈ sizes) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Fund k q := by
  obtain ⟨H,_,v⟩ := bounded_cost k h
  have t := (spacing L).mul_const (exp H)
  rw [zero_mul] at t
  filter_upwards [v,t.eventually (gt_mem_nhds zero_lt_one),
    (spacing L).eventually (gt_mem_nhds zero_lt_one)] with q c z a
  exact ⟨a.le,fun s e => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (c s e)) q.pos.le) z⟩

lemma Fund.slack (v : Fund k q) (j : ℕ) (y : 0 < s) (e : FitTime q s) :
    (q.a^(j+1))^s * tempZ k q s < perSlice k q j ^ s := by
  have b := (mul_le_mul_of_nonneg_right (pow_le_of_le_one q.pos.le v.1 y.ne')
    (exp_pos (heatCost k q s)).le).trans_lt (v.2 s e)
  rw [scale_heat,perSlice,pow_succ,mul_pow,mul_pow]
  have g := normal_pos k q
  have a := q.pos
  rw [show (q.a^j)^s*q.a^s*(exp (heatCost k q s)*normalizer k q^s) =
    (q.a^j)^s*normalizer k q^s*(q.a^s*exp (heatCost k q s)) by ring]
  exact mul_lt_of_lt_one_right (by positivity) b

lemma Fund.settle (v : Fund k q) (j : ℕ) (u : 0 < m)
    (e : FitTime q d) (z : m+d = lengthT q) :
    perSlice k q (j+1)^m * tempZ k q d ≤ (q.a^j)^m * tempZ k q (lengthT q) := by
  rw [scale_heat k q d,perSlice,← normal_exact,← z,pow_add,pow_succ,mul_pow,mul_pow]
  have b := (mul_le_mul_of_nonneg_right (pow_le_of_le_one q.pos.le v.1 u.ne')
    (exp_pos (heatCost k q d)).le).trans_lt (v.2 d e)
  have g := normal_pos k q
  have a := q.pos
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity) b.le)
  ring

end YMCS.Marked.Shell.LocalPhase
end
