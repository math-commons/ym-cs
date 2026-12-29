import StripCutWordBandEventL2WilsonDispAverage
/-! Exact loss in squared amplitude equals the mean two-staple trace deficit. The loss is gauge invariant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]

lemma half_one : halfTrace 1 = 1 := by
  change ((1 : Torus.Block).trace.re / 2) = 1
  norm_num [Matrix.trace_fin_two]

lemma mean_left (c : ℝ) (f : J → ℝ) : mean (fun j => c * f j) = c * mean f := by
  rw [mean,← Finset.mul_sum,mean,mul_div_assoc]

lemma mean_diff [Nonempty J] (f : J → ℝ) :
    mean (fun j => 1 - f j) = 1 - mean f := by
  have q : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  simp only [mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,
    div_self q.ne']

def loss (U : J → SU) :=
  1 - mean (fun i => mean fun j => halfTrace ((U i)⁻¹ * U j))

lemma loss_eq [Nonempty J] (U : J → SU) :
    loss U = mean (fun i => mean fun j => 1 - halfTrace ((U i)⁻¹ * U j)) := by
  simp only [mean_diff,loss]

lemma loss_gauge (U : J → SU) (A B : SU) : loss (fun j => A * U j * B⁻¹) = loss U := by
  have e (i j : J) :
      (A * U i * B⁻¹)⁻¹ * (A * U j * B⁻¹) = B*((U i)⁻¹ * U j)*B⁻¹ := by group
  simp only [loss,e,half_conj]

theorem amplitude {U : J → SU} {k : ℝ} {G : SU} (e : average U = k • G.val) :
    k^2 = 1 - loss U := by
  have h (i : J) : mean (fun j => halfTrace ((U i)⁻¹ * U j)) =
      k * halfTrace ((U i)⁻¹ * G) := by simpa only [mul_one] using forward e (U i)⁻¹ 1
  have v : mean (fun i => halfTrace ((U i)⁻¹ * G)) = k := by
    simpa only [one_mul,inv_mul_cancel,half_one,mul_one] using backward e 1 G
  simp only [loss,h,mean_left,v]
  ring

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
