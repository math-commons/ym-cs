import TerminalRoof
import FlatCap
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
variable {f : Test M} {S T A z R : ℝ}
variable {p : Budget} {K J H L v : ℝ} {U : Field M}

variable {ζ : ℂ}

/-- Normalized by the pointwise modulus, extended by zero through zeros. -/
def direction (ζ : ℂ) (Y : Laws M) (V : Field M) := (ζ * Y.a V) / (‖Y.a V‖ : ℂ)

structure Sector (ζ : ℂ) (Y : Laws M) (S : ℝ) : Prop where
  unit : ‖ζ‖ = 1
  admits : ∀ V, energy V ≤ S → 1/2 ≤ (direction ζ Y V).re

theorem fixed_threshold {I : Type} (z : I → ℂ) (Y : I → Laws M) (u : ∀ i, ‖z i‖ = 1)
    (a : ∀ V, energy V = 0 → ∀ i, 3/4 ≤ (direction (z i) (Y i) V).re)
    (b : ∀ V, energy V = 0 → ∀ᶠ U in 𝓝 V, ∀ i,
      ‖direction (z i) (Y i) U - direction (z i) (Y i) V‖ ≤ 1/4) :
    ∃ S : ℝ, 0 < S ∧ ∀ i, Sector (z i) (Y i) S := by
  obtain ⟨S,s,j⟩ := YMCS.FlatCap.uniform (p := fun i => direction (z i) (Y i))
    energy_continuous energy_nonneg a b
  exact ⟨S,s,fun i => ⟨u i,fun V h => j V h i⟩⟩

theorem Sector.nonzero (e : Sector ζ Y S) (V : Field M) (u : energy V ≤ S) :
    Y.a V ≠ 0 := by
  intro h
  have j := e.admits V u
  norm_num [direction,h] at j

def far (M : Shape) (S : ℝ) : Test M :=
  (Test.sure M).restrict {V | S < energy V}
    (measurableSet_lt measurable_const energy_continuous.measurable)

theorem far_away (M : Shape) (S : ℝ) : Away (far M S) S := by
  intro V h
  by_contra! k
  simp [far,Test.restrict,Set.indicator,not_lt_of_ge k.le] at h

theorem Sector.point (e : Sector ζ Y S) (V : Field M) :
    ‖Y.a V‖/2 - 3/2 * (‖Y.a V‖ * (far M S).w V) ≤ (ζ*Y.a V).re := by
  by_cases j : energy V ≤ S
  · have h := e.admits V j
    rw [direction,Complex.div_ofReal_re] at h
    have b := (le_div_iff₀ (norm_pos_iff.mpr (e.nonzero V j))).mp h
    linarith only [b,mul_nonneg (norm_nonneg (Y.a V)) ((far M S).lo V)]
  · have d : (far M S).w V = 1 := by
      simp [far,Test.restrict,Set.indicator,Test.sure,lt_of_not_ge j]
    have t := Complex.re_le_norm (-(ζ*Y.a V))
    rw [Complex.neg_re,norm_neg,norm_mul,e.unit] at t
    rw [d]
    linarith only [t]

end
end YMCS.Torus.Vacuum.Forest
