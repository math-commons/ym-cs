import NoiseEvent
import RejectIdentity
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ : ℝ}

variable {a : Cut l M} {f : Test (fine l M)} {g : Test M}

/-- When all noise angles are small, the two face events cover the rejection. -/
def Covers (a : Cut l M) (f : Test (fine l M)) (g : Test M) (ρ : ℝ) :=
  ∀ U V, (∀ e, defect ((V * (predict l M U)⁻¹) e) ≤ ρ) →
    a.accept U V = 1 ∨ 1 ≤ f.w U + g.w V

theorem Covers.point (h : Covers a f g ρ) (p : 0 ≤ s) (U : Field (fine l M)) (V : Field M) :
    Test.joint a.reject (Test.sure M) s U V ≤
      kernel l M s U V * f.w U + Test.joint (Cut.whole l M) g s U V + spikes s ρ U V := by
  have q := Cut.kernel_nn s U V
  have b := Test.joint_nn (Cut.whole l M) g s U V
  have z := mul_nonneg q (f.lo U)
  by_cases d : ∀ e, defect ((V * (predict l M U)⁻¹) e) ≤ ρ
  · have nn : 0 ≤ spikes s ρ U V := sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg q (exp_pos _).le) (exp_pos _).le
    refine le_add_of_le_of_nonneg ?_ nn
    rcases h U V d with m|m
    · simp only [Test.joint,Cut.K,Cut.reject,m,sub_self,mul_zero,zero_mul]
      exact add_nonneg z b
    · refine (Test.joint_le _ _ _ _ _).trans ?_
      simp only [Test.joint,Cut.K,Cut.whole,mul_one,← mul_add]
      exact le_mul_of_one_le_right q m
  push Not at d
  obtain ⟨e,k⟩ := d
  exact le_add_of_nonneg_of_le (add_nonneg z b)
    ((Test.joint_le _ _ _ _ _).trans (spikes_pay p U V e k))

theorem Covers.back (h : Covers a f g ρ) (p : 0 ≤ s) (U : Field (fine l M)) :
    (a.fail p).w U ≤ f.w U + (Test.back (Cut.whole l M) p g).w U + noiseCost M s ρ := by
  have j : Integrable (kernel l M s U) (prior M) := by
    rw [show kernel l M s U = Test.joint (Cut.whole l M) (Test.sure M) s U by
      ext V; simp only [Test.joint,Cut.K,Cut.whole,Test.sure,mul_one]]
    exact Test.joint_int (Cut.whole l M) (Test.sure M) p U
  have k := j.mul_const (f.w U)
  have b := Test.joint_int (Cut.whole l M) g p U
  have d := spikes_int s ρ U
  have m := integral_mono (Test.joint_int a.reject (Test.sure M) p U)
    ((k.add b).add d) (h.point p U)
  rw [integral_add' (k.add b) d,integral_add' k b,integral_mul_const,
    kernel_mass,one_mul,spikes_avg] at m
  exact m

end
end YMCS.Torus.Vacuum.Forest
