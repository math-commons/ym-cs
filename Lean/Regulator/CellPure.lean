import CellColumn
import CellSignedLaw
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Strip
variable [DecidableEq J] {b : J} {p : 0 ≤ β}
    {h : Amplifies (fun z => z^r) F} (q : Keeps (filled _) b F)
    (T : Gate (model p j h) I)

theorem trivial (N : Shape) : Amplifies (fun z => z^0) (fun _ : AllMat (Row N) => (1 : Mat Unit)) :=
  ⟨continuous_const,by simp,by simp,fun _ _ => PosSemidef.one,by simp⟩

def column (T : Gate (model p j h) I) (b : J) (x : Links N) :
    Matrix I Unit ℂ := Matrix.of fun i _ => T.Q x i b

def pureGate (q : Keeps (filled _) b F) (T : Gate (model p j h) I) :
    Gate (model p j (trivial N)) I where
  Q := column T b
  cont := continuous_matrix fun _ _ => T.cont.matrix_elem _ _
  eqn := by
    intro y x i k
    change ((T.Q y)ᴴ * T.Q x) b b = _
    rw [T.eqn]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun v => ?_
    dsimp only
    rw [compress_p p h q,if_pos rfl]
    change _ = tile β j y x v * (1 : Mat Unit) i k
    simp

lemma pure_mean (y x : Links N) :
    ((pureGate q T).Q y)ᴴ * (pureGate q T).Q x = (↑(folded β j y x) : ℂ) • (1 : Mat Unit) := by
  ext i k
  change ((T.Q y)ᴴ * T.Q x) b b = _
  rw [row_mean q T,if_pos rfl]
  simp

end Plane

end Bridge

end
end YMCS.Torus
