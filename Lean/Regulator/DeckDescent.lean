import DeckRead
import UniqueCompact
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N)

def Double.lower (_a : Double M N) (Z : Field N) : Field M := fun i => Z (placeSheet N i.1 false,i.2)

lemma Double.fixed_lower (Z : Field N) (e : a.roll Z = Z) : a.copy (a.lower Z) = Z := by
  funext i
  rcases i with ⟨y,j⟩
  change Z (placeSheet N (a.project y) false,j) = _
  by_cases g : placeSheet N (a.project y) false = y
  · rw [g]
  rw [a.turn_unique (a.back _ _) g]
  exact congrFun e (y,j)

lemma Double.turn_twice (V : Field N) : a.roll (a.roll V) = V := by
  funext i
  exact congrArg V (Prod.ext (a.sitePair.twice i.1) rfl)

lemma Double.roll_tree (Z : Field (fine l N)) (h : OnTree l N Z) :
    OnTree l N ((a.finer l).roll Z) := by
  refine tree_iff.mpr fun i => ?_
  exact tree_iff.mp h ⟨_,(a.roll_marked i.val.1 i.val.2).mpr i.property⟩

lemma Double.down_tree (Z : Field (fine l N)) (h : OnTree l N Z)
    (g : (a.finer l).roll Z = Z) : OnTree l M ((a.finer l).lower Z) := by
  intro x
  have u := a.frame ((a.finer l).lower Z) (placeSheet (fine l N) x false)
  rw [(a.finer l).fixed_lower Z g,(a.finer l).back] at u
  exact u.symm.trans (h _)

lemma Double.copy_limit : Tendsto a.copy (𝓝 1) (𝓝 1) := by
  exact tendsto_pi_nhds.mpr fun i => (continuous_apply (A := fun _ => SU)
    (a.project i.1,i.2)).tendsto (1:Field M)

lemma Double.roll_limit : Tendsto a.roll (𝓝 1) (𝓝 1) := by
  exact tendsto_pi_nhds.mpr fun i => (continuous_apply (A := fun _ => SU)
    (a.turn i.1,i.2)).tendsto (1:Field N)

lemma Double.lower_limit : Tendsto a.lower (𝓝 1) (𝓝 1) := by
  exact tendsto_pi_nhds.mpr fun i => (continuous_apply (A := fun _ => SU)
    (placeSheet N i.1 false,i.2)).tendsto (1:Field N)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
