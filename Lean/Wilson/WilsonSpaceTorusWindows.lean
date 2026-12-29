import WilsonSpaceBlendSignals
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
/-!
# Continuous spatial test functions on the unit two-torus
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


abbrev Area := UnitAddCircle × UnitAddCircle
abbrev Window := {f : C(Area,ℂ) // ‖f‖ ≤ 1}

instance : Nonempty Window := ⟨⟨0,by simp⟩⟩

def chart (N : Shape) : Plane.Base N →+ Area where
  toFun v := (ZMod.toAddCircle v.1,ZMod.toAddCircle v.2)
  map_zero' := by simp
  map_add' := by intro x y; simp

def sample (N : Shape) (f : Window) (x : Plane.Base N) :=
  f.val (chart N x) / (Fintype.card (Plane.Base N) : ℂ)

def windows (n : ℕ) : Window := TopologicalSpace.denseSeq Window n

theorem dense_windows (f : Window) {δ : ℝ} (d : 0 < δ) :
    ∃ n, dist f (windows n) < δ :=
  Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Window) f δ d

theorem sample_card {f : Plane.Base N → ℂ} {M : ℝ} (p : ∀ x, ‖f x‖ ≤ M) :
    ∑ x, ‖f x / (Fintype.card (Plane.Base N):ℂ)‖ ≤ M := by
  have e : (Fintype.card (Plane.Base N):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [norm_div,Complex.norm_natCast,← sum_div]
  rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) e.symm)]
  exact (sum_le_card_nsmul _ _ _ (fun x _ => p x)).trans_eq
    (by rw [card_univ,nsmul_eq_mul,mul_comm])

theorem sample_mass (N : Shape) (f : Window) :
    ∑ x, ‖sample N f x‖ ≤ 1 :=
  sample_card (N:=N) (f:=fun x => f.val (chart N x))
    (fun x => (f.val.norm_coe_le_norm (chart N x)).trans f.property)

theorem sample_lip (N : Shape) (f g : Window) :
    ∑ x, ‖sample N f x - sample N g x‖ ≤ dist f g := by
  simp_rw [sample,← sub_div]
  apply sample_card (N:=N)
  intro x
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (chart N x)

#print axioms chart
#print axioms dense_windows
#print axioms sample_mass
#print axioms sample_lip
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
