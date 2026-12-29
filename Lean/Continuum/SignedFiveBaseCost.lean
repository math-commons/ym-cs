import SignedFiveShortPrice
/-! Use the same positive reference per slice for the different comparison tori. -/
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

def tempZ (k : ℤ) (q : Mesh 1) (s : ℕ) :=
  heatZ (beta 1 q.a) k s (lengthA q) (lengthB q)

def normalizer (k : ℤ) (q : Mesh 1) :=
  exp (log (tempZ k q (lengthT q)) / (lengthT q:ℝ))

def perSlice (k : ℤ) (q : Mesh 1) (j : ℕ) := q.a^j * normalizer k q

lemma temp_pos (k : ℤ) (q : Mesh 1) (s : ℕ) : 0 < tempZ k q s :=
  heat_positive (beta_pos q).le k _ _ _

lemma normal_pos (k : ℤ) (q : Mesh 1) : 0 < normalizer k q := exp_pos _

lemma per_slice_pos (k : ℤ) (q : Mesh 1) (j : ℕ) : 0 < perSlice k q j :=
  mul_pos (pow_pos q.pos _) (normal_pos _ _)

lemma scale_heat (k : ℤ) (q : Mesh 1) (s : ℕ) :
    tempZ k q s = exp (heatCost k q s) * normalizer k q ^ s := by
  have e : heatCost k q s = log (tempZ k q s) -
    (s:ℝ)/(lengthT q:ℝ) * log (tempZ k q (lengthT q)) := rfl
  rw [e,normalizer,← exp_nat_mul,← exp_add,show (s:ℝ)/(lengthT q:ℝ) * log (tempZ k q (lengthT q)) =
    (s:ℝ) * (log (tempZ k q (lengthT q)) / (lengthT q:ℝ)) by ring,sub_add_cancel,exp_log (temp_pos _ _ _)]

lemma normal_exact (k : ℤ) (q : Mesh 1) : normalizer k q ^ lengthT q = tempZ k q (lengthT q) := by
  have g : 0 < (lengthT q:ℝ) := Nat.cast_pos.mpr (q.sides 2).pos
  rw [normalizer,← exp_nat_mul,mul_div_cancel₀ _ g.ne',exp_log (temp_pos _ _ _)]

end YMCS.Marked.Shell.LocalPhase
end
