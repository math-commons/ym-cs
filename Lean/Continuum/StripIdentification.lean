import StripDense
/-! Matching at times one and two suffices to transfer the non-vacuum criterion to a given plane representation. -/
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


open MeasureTheory
variable {μ h : ℝ} {S : Spectrum F} {L : ℕ → ℝ}
  {P : ℕ → MatrixEntries} {ν : FiniteMeasure Heat}
  {g : ℝ → ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]

theorem Laplace.positive_iff (w : Laplace ρ g) (p : 0 < s) :
    0 < ρ (Set.Ioi 0) ↔ g (2*s) < g s := by
  refine ⟨w.strict p,fun a => ?_⟩
  have q := w.two_times p.le
  by_contra! r
  have t := le_antisymm r bot_le
  have i : ρ.real (Set.Ioi 0) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr t
  linarith

theorem transfer_signal (f : Limit S L P μ h ν)
    (e : ∀ n : ℕ, Tendsto (fun j => corr S L P μ h j (n+1)) atTop (𝓝 (g (n+1))))
    (w : Laplace ρ g) (p : 0 < s) :
    Persists S L P μ h s ↔ 0 < ρ (Set.Ioi 0) := by
  have q (n : ℕ) : g (n+1) = physical ν (n+1) :=
    tendsto_nhds_unique (e n) (f.represented _ (by positivity))
  have a : g 1 = physical ν 1 := by simpa using q 0
  have b : g (2*1) = physical ν (2*1) := by norm_num; simpa using (show g 2 = physical ν 2 by
    convert q 1 using 2 <;> norm_num)
  rw [f.nonzero s p, (spectral_laplace ν).positive_iff (by norm_num : (0:ℝ) < 1),
    w.positive_iff (by norm_num : (0:ℝ) < 1),a,b]

end Strip

end Exterior
end YMCS.Five
end
