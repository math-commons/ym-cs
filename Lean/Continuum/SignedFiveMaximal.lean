import SignedFiveTile
/-! An explicit rectangular grid, using all cell positions allowed by the seam condition. -/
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

abbrev Addresses (N : Shape) (r : ℕ) :=
  ∀ d : Axis, Fin (((N d).val-3)/(radius r+1))

def addresses (N : Shape) (r : ℕ) (j : Addresses N r) : Index := fun d => (j d).val

lemma all_tiles (N : Shape) (r : ℕ) : Tiling N r (addresses N r) := by
  constructor
  · intro i j e
    exact funext fun d => Fin.ext (congrFun e d)
  intro j d
  have y : 0 < radius r+1 := Nat.succ_pos _
  have h : (j d).val+1 ≤ ((N d).val-3)/(radius r+1) := (j d).isLt
  have g := (Nat.le_div_iff_mul_le y).mp h
  rw [Nat.mul_comm] at g
  have a := Nat.le_mul_of_pos_left ((j d).val+1) y
  change (radius r+1)*((j d).val+1)+2 < (N d).val
  omega

lemma all_tiles_iff (N : Shape) (r : ℕ) (a : Index) :
    (∃ j, addresses N r j = a) ↔ ∀ d, (radius r+1)*(a d+1)+2 < (N d).val := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (all_tiles N r).fit j
  intro v
  have h (d : Axis) : a d < ((N d).val-3)/(radius r+1) := by
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_)
    rw [Nat.mul_comm]
    change (radius r+1)*(a d+1) ≤ (N d).val-3
    have := v d
    omega
  exact ⟨fun d => ⟨_,h d⟩,rfl⟩

end YMCS.Marked.Shell.LocalPhase
end
