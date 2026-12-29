import BulkArea
import SequenceUniform
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart Vacuum.Forest.Coupling
open Vacuum.Slice.Continuation.Combined.Axial (doubled halved input_ratio)
variable {R a g : ℝ} {m : ℕ+} {M : Shape}

def twin (m : ℕ+) (M : Shape) := ∀ j, m.val ≤ (M j).val ∧ (M j).val ≤ 2*m.val

lemma close_double (m : ℕ+) : twin m (doubled m) := by
  intro j
  change m.val ≤ 2*m.val ∧ 2*m.val ≤ 2*m.val
  omega

lemma close_half (m : ℕ+) : twin m (halved m) := by
  intro j
  unfold halved
  split
  · exact ⟨le_rfl,by omega⟩
  exact close_double m j

def chartBox (R : ℝ) := Set.Icc (fun _ : Axis => R/2) (fun _ : Axis => 3*R)

def sample (p : 0 < a) (h : 2 ≤ m.val) (e : |a*m.val-R| ≤ a/2) (c : twin m M) :
    Mesh R :=
  ⟨a,p,M,fun j => h.trans (c j).1,m,h,e⟩

lemma fit_sample (p : 0 < a) (h : 2 ≤ m.val) (e : |a*m.val-R| ≤ a/2)
    (c : twin m M) (t : a ≤ R) : lengths (sample p h e c) ∈ chartBox R := by
  obtain ⟨x,y⟩ := abs_le.mp e
  constructor
  · intro j
    change R/2 ≤ a*(M j).val
    exact le_trans (by linarith : R/2 ≤ a*m.val) (by gcongr; exact (c j).1)
  intro j
  change a*(M j).val ≤ 3*R
  have v : ((M j).val:ℝ) ≤ 2*m.val := by exact_mod_cast (c j).2
  linarith only [y,t,mul_le_mul_of_nonneg_left v p.le]

end
end YMCS.Torus.ObservationGrid
