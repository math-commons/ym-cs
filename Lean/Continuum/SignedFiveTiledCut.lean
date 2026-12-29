import SignedFiveMaximal
import SignedFiveTileGate
/-! Full aligned exclusion for all three orientations at all internal base sites. -/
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

theorem all_tilings (k : ℤ) (h : L ∈ sizes) (r m : ℕ) (v : m+1 ≤ radius r)
    (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (ι : Type) (x : ι → Index), Tiling q.sides r x →
      ∀ (A : Finset ι) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
        ‖1-tiled k q r m t x A‖ ≤ q.a^(j+1) := by
  filter_upwards [full_cut k h r p y j,all_fit h (fit_fixed L (m+1))] with q a b I x g A t z
  rw [← tile_law k q v]
  exact a I x _ t z (g.certifies v t b) A

def tileMass (k : ℤ) (q : Mesh 1) (r m : ℕ) (t : ℝ) :=
  tiled k q r m t (addresses q.sides r) univ

theorem tile_mass (k : ℤ) (h : L ∈ sizes) (r m : ℕ) (v : m+1 ≤ radius r)
    (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      ‖1-tileMass k q r m t‖ ≤ q.a^(j+1) ∧ 1/2 ≤ ‖tileMass k q r m t‖ := by
  filter_upwards [all_tilings k h r m v p y j,all_tilings k h r m v p y 0,
    (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with q a b z t e
  refine ⟨a _ _ (all_tiles _ _) univ t e,?_⟩
  have g : ‖1-tileMass k q r m t‖ ≤ q.a := by
    simpa only [tileMass,Nat.zero_add,pow_one] using b _ _ (all_tiles _ _) univ t e
  have u := norm_sub_norm_le (1:ℂ) (tileMass k q r m t)
  rw [norm_one] at u
  linarith

end YMCS.Marked.Shell.LocalPhase
end
