import StripCutWordBandSurvey
/-! A persistent compact band away from both ratio endpoints gives a quantitative lower bound orthogonal to the entire ground space. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

lemma step_decreases (A : Law) (i n : ℕ) :
    0 ≤ step A.data i (n+1) ∧ step A.data i (n+1) ≤ step A.data i n := by
  obtain ⟨ρ,e⟩ := A.spectral {i} (fun _ => 1)
  have u := Mixed.weights e
  rw [(u (n+1)).2,(u n).2]
  constructor
  · exact integral_nonneg_of_ae (e.support.mono fun x a => weight_pos _ x a)
  refine integral_mono_ae (u _).1 (u _).1 ?_
  filter_upwards [e.support] with x h
  rw [Mixed.weight_succ]
  exact mul_le_of_le_one_left (weight_pos _ x h) (exp_le_one_iff.mpr (neg_nonpos.mpr h))

lemma curvature_step (A : Law) (i : ℕ) :
    (A.data 2 i i).re + (A.data 4 i i).re - 2*(A.data 3 i i).re ≤ step A.data i 0 := by
  have p := (step_decreases A i 0).2
  have q := (step_decreases A i 1).1
  norm_num [Mixed.step] at p q ⊢
  linarith only [p,q]

theorem Survey.lower (v : Survey g k U H₀ ψ φ A ι)
    (p : ∀ i, 0 < α i) (q : 0 < g) (e : 0 ≤ η)
    (h : Persistent g k U H₀ ψ φ i η κ) :
    4*(η^2*κ) ≤ ‖center (origin A (ι i))‖^2 :=
  (mul_le_mul_of_nonneg_left ((v.curvature p q e h).trans (curvature_step A (ι i)))
    (by norm_num)).trans (sharp_step A _)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
