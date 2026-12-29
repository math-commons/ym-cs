import FluctuationEnergy
import HaarEvent
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.Vertices YMCS.PhysicalScalar YMCS.PhysicalRows
variable {τ t : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A 1 1))
    {Y : Laws (fine l M)} {P Q : Parameters} {q K J : ℝ}

variable {m H : ℝ}

def Centered (Y : Laws M) (F K J : ℝ) :=
  ∀ V, Y.live V → |F * (Y.loss V - Y.loss 1)| ≤ K * energy V + J

def energyWeight (c F : ℝ) (V : Field M) := c*F*energy V

namespace Centered
variable {F c : ℝ} {Z : Laws M}

lemma bare (β : ℝ) (k : ℤ) (F : ℝ) : Centered (Laws.start M β k) F 0 0 := by
  intro V v
  rw [Laws.zero_loss _ _ v,Laws.zero_loss _ _ (Laws.nonzero _ _ _)]
  simp

theorem tilt (h : Centered Z F K J) (g : Z.good) (a : 0 < F) (u : 0 < c)
    (f : Test M) :
    LocalTilt Z f (J/F) (K/(c*F^2)) (energyWeight c F) := by
  intro V _ v
  have k := h V (Laws.alive g v)
  apply (mul_le_mul_iff_right₀ a).mp
  refine ((le_abs_self _).trans k).trans_eq ?_
  unfold energyWeight
  field_simp
  ring

theorem probe [LinearOrder (Free l M)]
    (h : Centered Y F K J) (g : Y.good) (r : ThreeSources Y W P q)
    (c : Controls m H W) (a : 0 < m)
    (e : 0 ≤ q) (b : q ≤ F) (u : 0 ≤ K) :
    ThreeSources.RealBound Y W P q (K*(8/(m*amplitude P))) J := by
  intro X x
  have d := h _ (r.difference g X x).1
  rw [abs_mul,abs_of_nonneg (e.trans b)] at d
  rw [abs_mul,abs_of_nonneg e,mul_assoc]
  exact ((mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans d).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (fluctuation_energy W c a X x) u) J)

end Centered

end
end YMCS.Torus.Vacuum.Comparison
