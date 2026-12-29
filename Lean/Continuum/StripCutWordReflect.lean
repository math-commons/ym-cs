import StripCutWordWeight
/-! Reflection inequalities for arbitrary sums of translated words of a common positive width, with repeats allowed. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

theorem reflection (u : HeatList f X) (a : ∀ i, Bounded (Q i) 1)
    (m : 0 < μ) (l : 0 < t) (r : 0 < t-2*h)
    (c : ∀ b : ℝ, 0 < b → b < t-2*h → ∀ D z, form D z (E b) = (pairValue X Q k μ h t b D z : ℂ))
    (ι : ℕ → ℕ) (D : Finset ℕ) (z : ℕ → ℂ)
    (p : ∀ i ∈ D, 0 < τ i ∧ 2*τ i < t-2*h) :
    0 ≤ form D z (reflectedTable E ι τ) := by
  let B := fun b i j => E b i j / (factor X t h : ℂ)
  have y := factor_pos u l r
  have w (b : ℝ) (v : 0 < b) (j : b < t-2*h) (A : Finset ℕ) (z : ℕ → ℂ) :
      form A z (B b) = (value X Q k μ (t-2*h) b A z : ℂ) := by
    unfold B
    rw [form_div,c b v j,factor_value u l r,← Complex.ofReal_div,mul_div_cancel_left₀ _ y.ne']
  have q := reflection_form u a m r w ι D z p
  change 0 ≤ form D z (fun i j => reflectedTable E ι τ i j / (factor X t h : ℂ)) at q
  rw [form_div] at q
  have b := mul_nonneg q (show (0:ℂ) ≤ ↑(factor X t h) from Complex.zero_le_real.mpr y.le)
  rwa [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr y.ne')] at b

theorem WordLimits.reflected {U : ℕ → Probes α R x y d} (w : WordLimits g k U φ h X Q)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (s : StrictMono φ) (u : HeatList f X) (a : ∀ i, Bounded (Q i) 1)
    (m : 0 < μ) (l : 0 < t) (v : 0 < t-2*h) :
    TorusPositive (fun b => recover (pairValue X Q k μ h t b)) (t-2*h) := by
  intro ι τ y D z
  refine reflection (k := k) u a m l v ?_ ι D z (fun i _ => y i)
  intro b q j
  exact (w t b μ l q j _ _ (arc p e r s (sub_pos.mpr j)) (arc p e r s q)).2.2

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
