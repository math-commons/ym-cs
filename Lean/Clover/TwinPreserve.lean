import TwinSide
/-!
# Arbitrary dilation of periodic links respects the site cut
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Axes
open YMCS.TreeQuotient (segment)
open Prediction YMCS.LatticePaths
variable {x : Site N} {i : Axis}

theorem paste (l : ℕ+) (c : Cut N) (B U V : Field (Cells.fine l N)) :
    Forest.straight l N ((lifted l c).paste B U V) =
      c.paste (Forest.straight l N B) (Forest.straight l N U) (Forest.straight l N V) := by
  funext e
  rcases c.side_or (c.long e.2) e.1 with h|h
  · exact near l c B U V e h
  have t := near l c B V U (c.edge e) h
  rw [← (lifted l c).paste_swap B U V,reverse,← c.paste_swap] at t
  change (if c.long e.2 then (Forest.straight l N ((lifted l c).paste B U V) (c.edge (c.edge e)))⁻¹
    else Forest.straight l N ((lifted l c).paste B U V) (c.edge (c.edge e))) =
    (if c.long e.2 then (c.paste (Forest.straight l N B) (Forest.straight l N U)
      (Forest.straight l N V) (c.edge (c.edge e)))⁻¹ else
      c.paste (Forest.straight l N B) (Forest.straight l N U)
        (Forest.straight l N V) (c.edge (c.edge e))) at t
  rw [c.edge_edge] at t
  split at t
  · exact inv_injective t
  exact t

theorem straight (l : ℕ+) (N : Shape) : Preserves (Forest.straight l N) :=
  ⟨continuous_pi fun _ => along_continuous _ _,fun c => ⟨lifted l c,paste l c⟩⟩

open YMCS.Torus.WilsonLoop.Time.Step

def project (l : ℕ+) (N : Shape) :
    (i : ℕ) → Field (Thermal.grid l N i) → Field N
  | 0, U => U
  | i+1, U => project l N i (Forest.straight l (Thermal.grid l N i) U)

theorem project_ok (l : ℕ+) (N : Shape) (i : ℕ) : Preserves (project l N i) := by
  induction i with
  | zero => exact ⟨continuous_id,fun c => ⟨c,fun _ _ _ => rfl⟩⟩
  | succ i ih => exact ih.compose (straight _ _)

#print axioms straight
#print axioms project_ok

end Axes

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
