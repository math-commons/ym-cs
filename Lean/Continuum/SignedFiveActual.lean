import SignedFiveReturn
/-! A common scale and denominator for the two signed obstructions. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

open MarkFlow
variable {T : Field (Cells.fine l M) → ℂ} {D : Window l M}

def pushedWord (k : ℤ) (q : Mesh 1) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site N) (U : Field N) :=
  density (beta 1 q.a) k U * physicalWord q d a z U

lemma pushed_int (k : ℤ) (q : Mesh 1) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site N) : Integrable (pushedWord k q d a z) (prior N) := by
  have c : Continuous (physicalWord q d a z) :=
    (continuous_finsetProd _ fun _ _ => (Y_continuous _ _ _).sub continuous_const).div_const _
  exact ((density_continuous _ _).mul c).integrable_of_hasCompactSupport (.of_compactSpace _)

def stillDue (r : ℕ) (D : Window l M) (τ : ℝ) (k : ℤ) (q : Mesh 1)
    (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)) :=
  tallyAt l τ k q d a z (unresolved r (radius (cooling l q))) +
    inCore D τ (cooling l q) (pushedWord k q d a z) / Z (Cells.fine l M) (beta 1 q.a) k

def discarded (D : Window l M) (τ : ℝ) (k : ℤ) (q : Mesh 1)
    (b : 0 ≤ cooling l q / τ) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine l M)) :=
  defects D τ (cooling l q) b (pushedWord k q d a z) / Z (Cells.fine l M) (beta 1 q.a) k

lemma actual_split (r : ℕ) (D : Window l M) (k : ℤ) (q : Mesh 1)
    (b : 0 ≤ cooling l q / τ) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine l M)) :
    discarded D τ k q b d a z - stillDue r D τ k q d a z =
      tallyAt l τ k q d a z (Forest.exterior M (radius (cooling l q))).w -
        tallyAt l τ k q d a z (unresolved r (radius (cooling l q))) := by
  rw [discarded,repartition D b (pushed_int k q d a z),add_div,stillDue,add_sub_add_right_eq_sub]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
