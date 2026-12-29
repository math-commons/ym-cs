import CurlWeights


open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Frequency

open Schur.Window YMCS.FourierMinimum Axial
variable (x : Site (fine l M)) (y : Site M) (i j a k b : Axis)
    (p : Mode (fine l M)) (q : Mode M)
variable (F : Axis → Axis → Mode M → ℂ) (o : Site M)
variable {s₀ B₀ : ℝ} (p₀ : 0 < s₀) (q₀ : s₀ ≤ 1) (v₀ : 0 ≤ B₀)

def Divide (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (s D : ℝ) :=
  ∀ (x : Site (fine l M)) (i j : Axis), ∃ F : Axis → Axis → Mode M → ℂ,
    (∀ a, amplitude l τ C x i j a = outputAt F a) ∧ ∀ u v, Samples s D (F u v)

def Estimate (l : ℕ+) (τ s D : ℝ) :=
  ∀ {N : Shape} {β : ℝ} {C : Schur.Cov (fine l N)}, Schur.Orbit τ (fine l N) β C →
    Divide l τ C s D

include old in
lemma raw_division (ht : 0 < τ)
    (e : ∀ a, amplitude l τ C x i j a = outputAt F a) :
    diff (unrotated B) (((x,i),k),j) =
      ∑ v, (((l.val:ℝ)^2)⁻¹ * symbolRow F (parent l M x) k v) • incidence v := by
  funext z
  obtain ⟨⟨y,a⟩,b⟩ := z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  rw [join,← e]
  apply mul_left_cancel₀ (by positivity : (l.val:ℝ)^2 ≠ 0)
  rw [mul_inv_cancel_left₀ (by positivity),response B old x y i j a k b ht]

include p₀ q₀ v₀ in
theorem face_test (ht : 0 < τ) (z : Estimate l τ s₀ B₀) :
    FaceTest l τ (decayAt s₀/2) (price s₀ B₀) := by
  rintro n M β C A v B ⟨⟨⟨x,i⟩,k⟩,j⟩
  have old := Inputs.solved v
  obtain ⟨F,t,w⟩ := z (data old).1 x i j
  refine ⟨_,raw_division B old x i j k F ht t,?_⟩
  have e := symbol_price x k F p₀ q₀ v₀ w
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left e (by positivity :
      0 ≤ ((l.val:ℝ)^2)⁻¹)).trans_eq (by rw [YMCS.Ward.Path.ratio,← inv_pow]; ring))
  rw [carries,carries,mul_sum]
  exact sum_le_sum fun z _ => by rw [abs_mul,abs_of_pos (by positivity :
    0 < ((l.val:ℝ)^2)⁻¹),mul_assoc]; exact le_rfl

include p₀ v₀ in
lemma price_nn : 0 ≤ price s₀ B₀ := by
  have h := decay_pos p₀
  have b : 0 < 1 - Real.exp (-(decayAt s₀/2)/3) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold price RootCount.price
  positivity

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
