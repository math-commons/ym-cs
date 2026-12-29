import SignedFiveRange
/-! The comparison length may depend on every occupied block independently. -/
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

def times (q : Mesh 1) (r : ℕ) := (q.sides 2).val / (2*(r+1))

lemma fits_repeat (q : Mesh 1) (v : 4*(r+1) ≤ (q.sides 2).val) :
    0 < times q r ∧ 2 ≤ span r (times q r) ∧ FitTime q (span r (times q r)) := by
  let s := (q.sides 2).val
  let w := 2*(r+1)
  have g : 0 < w := by unfold w; omega
  have y : 2*w ≤ s := by unfold w s; omega
  have t : 2 ≤ times q r := (Nat.le_div_iff_mul_le g).mpr y
  have a : span r (times q r) = w*(s/w) := by
    change 2*(s/w)*(r+1) = 2*(r+1)*(s/w)
    ring
  have h : s = s%w+w*(s/w) := (Nat.mod_add_div _ _).symm
  have b := Nat.mod_lt s g
  have m := Nat.mul_div_le s w
  rw [a]
  refine ⟨by omega,by omega,?_,m⟩
  change s ≤ 2*(w*(s/w))
  omega

lemma time_large (q : Mesh 1) (a : L 2/2 < lengths q 2)
    (b : FitTime q (span r i)) :
    L 2/16 * beta 1 q.a ≤ (span r i:ℝ) := by
  have g := q.pos
  rw [beta,mul_one,← mul_div_assoc,div_le_iff₀ g]
  have x : ((q.sides 2).val:ℝ) ≤ 2*(span r i:ℝ) := by exact_mod_cast b.1
  change L 2/2 < q.a * (q.sides 2).val at a
  linarith only [a,mul_le_mul_of_nonneg_left x g.le]

lemma time_small (q : Mesh 1) (h : L ∈ sizes) (a : lengths q 2 < 2*L 2)
    (b : FitTime q (span r i)) :
    (span r i:ℝ) ≤ L 2 * beta 1 q.a := by
  rw [beta,mul_one,← mul_div_assoc,le_div_iff₀ q.pos]
  have x : (span r i:ℝ) ≤ (q.sides 2).val := by exact_mod_cast b.2
  change q.a * (q.sides 2).val < 2*L 2 at a
  linarith only [a,mul_le_mul_of_nonneg_left x q.pos.le,h 2]

end YMCS.Marked.Shell.LocalPhase
end
