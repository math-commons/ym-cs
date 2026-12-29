import CalibratedScale

/-!
# An exact Rayleigh test on any positive power of the finite transfer matrix
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

variable {c δ : ℝ}

def FormBound (H : Strip.Cutoff.Panel) (m : ℕ) (B : ℝ) :=
  ∀ f : Slab.V H, (⟪f,tick H m f⟫_ℂ).re ≤ B * ‖f‖^2

lemma form_iff (q : 0 < m) (b : 0 ≤ B) :
    FormBound H m B ↔ Strip.Cutoff.raw H 0 ^ m ≤ B := by
  constructor
  · intro h
    by_cases j : 0 < Fintype.card H.J
    · let i := listing H ⟨0,j⟩
      have v := h (frame H i)
      rw [tick_eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,
        (frame H).orthonormal.1 i] at v
      simp only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,one_pow,mul_one,
        Complex.ofReal_re] at v
      simpa only [Strip.Cutoff.raw,pad,dif_pos j] using v
    simpa only [Strip.Cutoff.raw,pad,dif_neg j,zero_pow q.ne'] using b
  intro h f
  exact (tick_rayleigh H m f).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem form_cap (q : 0 < m) (i : 0 < δ) :
    FormBound H m (exp (m*(c+δ*ε))) ↔ weights H c δ 0 ≤ exp ε := by
  rw [form_iff q (exp_pos _).le,
    ← rpow_le_rpow_iff (weights_nn ..) (exp_pos _).le (show 0 < δ*m by positivity),
    ← show Strip.Cutoff.power (weights H c δ) (δ*m) 0 = weights H c δ 0 ^ (δ*m) from rfl,
    power_tick i,← Real.exp_mul,← le_div_iff₀' (exp_pos _),← exp_sub,
    show m*(c+δ*ε) = ε*(δ*m)- -(m:ℝ)*c by ring]

#print axioms form_iff
#print axioms form_cap

end YMCS.Five.Exterior.Slab.AlongTime
