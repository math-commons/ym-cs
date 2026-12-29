import StripCutWordOSRawDirect
/-! Two-stage limits commute with the linear operations needed to test a positive signal and a common rate. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}
variable {e : ℕ → ℕ} {h' : ℝ} {i : ℕ}

variable {a₁ a₂ : ℕ → ℕ → ℝ} {x₁ x₂ : ℝ}

lemma Nested.real {f : ℕ → ℕ → ℂ} {z : ℂ} (v : Nested f z) :
    Nested (fun a n => (f a n).re) z.re := by
  obtain ⟨y,t,u⟩ := v
  exact ⟨_,Complex.continuous_re.continuousAt.tendsto.comp t,
    u.mono fun _ h => Complex.continuous_re.continuousAt.tendsto.comp h⟩

lemma Nested.sub (v : Nested a₁ x₁) (u : Nested a₂ x₂) :
    Nested (fun i n => a₁ i n - a₂ i n) (x₁-x₂) := by
  obtain ⟨_,p,r⟩ := v
  obtain ⟨_,q,s⟩ := u
  exact ⟨_,p.sub q,(r.and s).mono fun _ h => h.1.sub h.2⟩

lemma Nested.scale (v : Nested a₁ x₁) (s : ℝ) :
    Nested (fun i n => s*a₁ i n) (s*x₁) := by
  obtain ⟨_,p,r⟩ := v
  exact ⟨_,p.const_mul s,r.mono fun _ h => h.const_mul s⟩

lemma Nested.lower (v : Nested a₁ x₁) (d : ∀ᶠ i in atTop, ∀ᶠ n in atTop, δ ≤ a₁ i n) :
    δ ≤ x₁ := by
  obtain ⟨_,p,r⟩ := v
  exact ge_of_tendsto p ((r.and d).mono fun _ h => ge_of_tendsto h.1 h.2)

lemma Nested.positive (v : Nested a₁ x₁) :
    0 < x₁ ↔ ∃ δ > 0, ∀ᶠ i in atTop, ∀ᶠ n in atTop, δ ≤ a₁ i n := by
  constructor
  · obtain ⟨_,p,r⟩ := v
    intro u
    refine ⟨_,half_pos u,?_⟩
    filter_upwards [p.eventually (lt_mem_nhds (half_lt_self u)),r] with i q h
    exact (h.eventually (lt_mem_nhds q)).mono fun _ a => a.le
  rintro ⟨_,h,a⟩
  exact h.trans_le (v.lower a)

lemma Nested.nonpos (v : Nested a₁ x₁) :
    x₁ ≤ 0 ↔ ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ n in atTop, a₁ i n < ε := by
  constructor
  · obtain ⟨_,p,r⟩ := v
    intro h ε e
    filter_upwards [p.eventually (gt_mem_nhds (h.trans_lt e)),r] with i q w
    exact w.eventually (gt_mem_nhds q)
  intro h
  by_contra! u
  obtain ⟨δ,p,r⟩ := v.positive.mp u
  obtain ⟨_,a,b⟩ := (r.and (h δ p)).exists
  obtain ⟨_,e,f⟩ := (a.and b).exists
  exact f.not_ge e

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
