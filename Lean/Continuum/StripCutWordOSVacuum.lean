import StripCutWordOSGround
/-! The empty first word produces an actual unit fixed vector for every common choice of selectors. -/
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

variable {U₀ : ListWords α R L D}

theorem Unified.vacuum (v : Unified g k U₀ H μ ψ φ C₀ A)
    (p : ∀ i, 0 < α i) (q : 0 < g) (l : Tendsto L atTop atTop)
    (e : ∀ i n, U₀ 0 i n = blank _ _ _) :
    ‖origin A 0‖ = 1 ∧ ∀ s, T s (origin A 0) = origin A 0 := by
  apply constant_origin
  intro t a
  obtain ⟨Z,_,w,_⟩ := v.windows 0
  rw [v.entry 0 0 0 le_rfl le_rfl _ a]
  refine tendsto_nhds_unique (w.outer t a 0 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [(l.comp v.volume.tendsto_atTop).eventually
    (eventually_gt_atTop (t+2*height H 0))] with i u
  have b := w.inner (φ i) t a (lt_sub_iff_add_lt.mpr u) 0 0
  refine tendsto_nhds_unique tendsto_const_nhds (b.congr' (.of_forall fun n => ?_))
  simp only [sampled,measurements,table,window,e]
  exact blank_entry (div_pos (by norm_num) (mul_pos (p _) q)).le _ _ _ _ _ _

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
