import StripLimit
/-! Translate the pressure-centered spectral estimate to the ground-shifted real energies of the strip comparison. Padded indices need zero strip amplitudes. -/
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

variable {d : ℕ} {A μ : ℝ}

def shifted (X : ℕ → ℝ) (μ : ℝ) (i : ℕ) :=
  if 0 < X i then ShortTrace.energy X i - ShortTrace.energy X 0 else μ/2

def width (A μ L : ℝ) := 2*√(108*(A*exp (-μ*L)))

theorem shifted_banded (h : Split X d t b ε μ) (hd : 0 < d) (p : 1 ≤ t) :
    banded (shifted X μ) d (2*√(108*ε)) (μ/2) := by
  have e (i : ℕ) (u : i < d) : |ShortTrace.energy X i + b| ≤ √(108*ε) := by
    have a := Real.sqrt_le_sqrt (h.1 i u).2
    rw [Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (zero_le_one.trans p)] at a
    exact (le_mul_of_one_le_left (abs_nonneg _) p).trans a
  constructor
  · intro i u
    rw [shifted,if_pos (h.1 i u).1,abs_le]
    constructor <;> linarith only [abs_le.mp (e i u), abs_le.mp (e 0 hd)]
  intro i u
  rw [shifted]
  split
  next a => exact h.2 i u a
  exact le_rfl

theorem shrink (A : ℝ) (m : 0 < μ) : Tendsto (width A μ) atTop (𝓝 0) := by
  have a : Tendsto (fun L : ℝ => -μ*L) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr m)
  have e := ((Real.tendsto_exp_atBot.comp a).const_mul A).const_mul 108
  have u := e.sqrt.const_mul 2
  simp only [mul_zero,Real.sqrt_zero] at u
  exact u

theorem shift_cubes (h : Fast F z d A μ) (hd : 0 < d) (l : Uniform F z (log d))
    (S : Spectrum F) (m : 0 < μ) :
    ∀ᶠ L : ℝ in atTop, 0 ≤ width A μ L ∧
      banded (shifted (S.L L L) μ) d (width A μ L) (μ/2) := by
  filter_upwards [eventually_ge_atTop 1,h.band hd l S m le_rfl] with L p u
  have i : L ∈ Set.Icc L (1*L) := ⟨le_rfl,by simp⟩
  exact ⟨by unfold width; positivity,shifted_banded (u L i L i) hd p⟩

end Strip

end Exterior
end YMCS.Five
end
