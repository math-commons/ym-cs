import CloverShellAlignment
import CloverShellLaw
/-! Separate the explicit spacing factor from a bounded, mesh-independent observable on a single common tile. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}

def probe (p : Label) (W : Tiles 1) := feature 0 p W
def singleLaw (β : ℝ) (k : ℤ) (x : Site N) := tileLaw (fun _ : Fin 1 => x) β k

lemma restrict_cont (i : Fin n) : Continuous (restrictOne i) := by
  apply continuous_pi
  intro e
  unfold restrictOne
  fun_prop

lemma feature_eq (l : Fin n) (p : Label) (W : Tiles n) :
    feature l p W = probe p (restrictOne l W) := rfl

lemma probe_cont (p : Label) : Continuous (probe p) :=
  (Y_continuous 1 (0 : Site (cube 7)) p).comp
    ((paste_cont unitTile).comp ((restrict_cont 0).prodMk continuous_const))

lemma probe_le (p : Label) (W : Tiles 1) : ‖probe p W‖ ≤ 1 :=
  Y_bound zero_le_one _ _ _

def coordinate (p : Label) (D : Tiles 1 → ℂ) := ∫ W, D W * probe p W ∂white 1

theorem target_tile (h : Wide N) (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    target β k p x = (β:ℂ) * coordinate p (singleLaw β k x) := by
  have a := law_read (fun _ : Fin 1 => x) β k (Y_continuous β x p)
    (Y:=fun W => (β:ℂ) * probe p W) (fun W U => chart (tile_single h x) W U 0 β p)
  refine a.trans ?_
  simp only [singleLaw,coordinate,← integral_const_mul,mul_left_comm _ (β:ℂ)]

end YMCS.Marked.Shell
end
