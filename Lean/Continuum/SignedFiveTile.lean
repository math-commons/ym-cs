import SignedFiveCellUnion
import SignedFiveOffset
import SignedFiveAlarm
/-! A cell may inspect all three forward faces on a cube of sites just inside it. -/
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

lemma constant_patch (N : Shape) (r : ℕ) : Box r (fun _ : Field N => (1:ℂ)) :=
  ⟨measurable_const,fun _ => norm_one.le,fun _ _ _ => rfl⟩

def tileProbe (N : Shape) (r m : ℕ) (v : m+1 ≤ r) (t : ℝ) :=
  carried (0 : Index) (mask ((constant_patch N r).cut v t) 0)

lemma tile_block (N : Shape) (v : m+1 ≤ r) (t : ℝ) (d : Axis) :
    block r d (tileProbe N r m v t) :=
  carry_block (mask_local _ _ d) (by simp)

lemma tile_spends (v : m+1 ≤ r) (t : ℝ) (i : ℕ) (g : ∀ d, m+1 ≤ (N d).val) :
    Spends r i (r+1) t (tileProbe N r m v t) := by
  apply shifted_bill (mask_spends g _ (cut_rare m t _) _ _)
  intro d
  simp only [Pi.zero_apply,zero_add]
  omega

structure Tiling (N : Shape) (r : ℕ) (x : ι → Index) : Prop where
  inj : Function.Injective x
  fit : ∀ j d, (radius r+1)*(x j d+1)+2 < (N d).val

lemma Tiling.certifies (g : Tiling N r x) (v : m+1 ≤ radius r) (t : ℝ)
    (a : ∀ d, m+1 ≤ (N d).val) :
    Certified N r t x (fun _ => tileProbe N (radius r) m v t) :=
  fun i _ => ⟨g.inj,g.fit,fun _ => tile_block _ _ _,fun _ => tile_spends v t i a⟩

end YMCS.Marked.Shell.LocalPhase
end
