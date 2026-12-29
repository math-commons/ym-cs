import LiftedValue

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


abbrev Variables (l : ℕ+) (M : Shape) := (AngleSlot M → ℝ) × (Slot l M → ℝ)

def penalty (ρ η : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  (ρ^2)⁻¹ * (distance l M (rawPoint (highField B η ρ u x)) (lift (atField ρ u)) / τ)

def LocalData (ρ η : ℝ) :=
  ∃ v : Variables l M → (AngleSlot (fine l M) → ℝ),
    Tendsto v (𝓝 0) (𝓝 0) ∧
    ∀ᶠ z in 𝓝 (0:Variables l M), readsAngles P z.1 z.2 (v z) ∧
      (∃ g, lift (atField ρ (v z)) = rotate g (rawPoint (highField B η ρ z.1 z.2))) ∧
      lowAt P z.1 z.2 = (l.val:ℝ) • SeriesGradient.total (jet G) (v z) +
        (penalty B ρ η z.1 z.2 : ℂ)

lemma agrees (old : Solved τ (fine l M) β C A)
    (f g : Variables l M → Field (fine l M)) (hf : Tendsto f (𝓝 0) (𝓝 1))
    (hg : Tendsto g (𝓝 0) (𝓝 1)) (a : ∀ᶠ z in 𝓝 0, ∃ k, g z = rotate k (f z)) :
    ∀ᶠ z in 𝓝 0, A (g z) = A (f z) := by
  obtain ⟨q,p,y⟩ := (data old).2.2.2
  filter_upwards [hf.eventually (near_small p),hg.eventually (near_small p),a] with z d e h
  obtain ⟨k,r⟩ := h
  rw [r] at e ⊢
  exact y _ k d e

lemma trial_sum (p : 0 < β) (v : AngleSlot (fine l M) → ℝ)
    (a : A (lift (atField ρ v)) = A (rawPoint (highField B η ρ u x))) :
    (l.val:ℝ) • (normalized ρ (normalizedAction β A) v : ℂ) +
      (penalty B ρ η u x : ℂ) = (trial B ρ η u x:ℂ) := by
  rw [normalized,normalizedAction,a,trial,view,energy,testCost,charge,penalty]
  simp only [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  rw [mul_add,mul_add]
  have k : (l.val:ℝ) ≠ 0 := by positivity
  field_simp

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
