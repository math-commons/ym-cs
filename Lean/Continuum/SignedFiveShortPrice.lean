import SignedFiveRange
/-! Uniform bound for every time comparison used by a stack with nonuniform slab widths. -/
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

def lengthT (q : Mesh 1) := (q.sides 2).val
def lengthA (q : Mesh 1) := (q.sides 0).val
def lengthB (q : Mesh 1) := (q.sides 1).val
def heatCost (k : ℤ) (q : Mesh 1) (s : ℕ) :=
  penalty (beta 1 q.a) k (lengthT q) s (lengthA q) (lengthB q)

lemma short_bound (v : lengths q 2 < 2*L 2) (p : 0 < δ) (c : 0 < C)
    (z : |penalty (beta 1 q.a) k (2*blocks δ q) (lengthT q) (lengthA q) (lengthB q)| ≤ C)
    (f : FitTime q s) (e : 1+6*blocks δ q ≤ s) :
    heatCost k q s ≤ slope C / δ * (2*L 2) := by
  let u := lengthT q - s
  have y : lengthT q = s+u := (Nat.add_sub_of_le f.2).symm
  have b := gap_fraction (beta_pos q).le (blocks_pos δ q) y e z
  have a := (slope_pos c.le).le
  refine b.trans ?_
  have g : (u:ℝ)*q.a ≤ 2*L 2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le (lengthT q) s)) q.pos.le).trans v.le
  refine le_trans (le_of_eq (show _ = share (blocks δ q) (slope C) * u by
    rw [share,← mul_div_assoc,div_mul_eq_mul_div])) ?_
  refine (mul_le_mul_of_nonneg_right (share_small a p q) (Nat.cast_nonneg u)).trans ?_
  rw [mul_assoc,mul_comm q.a]
  exact mul_le_mul_of_nonneg_left g (div_nonneg a p.le)

def Within (k : ℤ) (q : Mesh 1) (C : ℝ) := ∀ s, FitTime q s → heatCost k q s ≤ C

theorem bounded_cost (k : ℤ) (h : L ∈ sizes) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, Within k q H := by
  obtain ⟨δ,p,t⟩ := free_space h (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨C,c,z⟩ := bound_arm (commonArm 0 L p)
    (physicalArm h 2) (physicalArm h 0) (physicalArm h 1) k
  have e := h 2
  have g := slope_pos c.le
  refine ⟨slope C / δ * (2*L 2),by positivity,?_⟩
  filter_upwards [t,z,middle h] with q y b v s f
  simp only [commonArm,span,Nat.zero_add,mul_one] at b
  refine short_bound (v 2).2 p c b f (y s ?_)
  have l : ((q.sides 2).val:ℝ) ≤ 2*s := by exact_mod_cast f.1
  linarith

end YMCS.Marked.Shell.LocalPhase
end
