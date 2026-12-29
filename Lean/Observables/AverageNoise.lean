import AverageActual

/-!
# One signed outside test and a freely chosen score
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Average
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}


open Matrix
open scoped ComplexOrder MatrixOrder
variable {P₀ Q₁ W₁ : Matrix H.J H.J ℂ}
  {τ : ℕ → ℝ}

open scoped Matrix.Norms.Frobenius
variable {I : Type} [Fintype I] {Y Z U₀ V₁ : Matrix I I ℂ}
  {κ : Type} [Fintype κ] {η γ : ℝ}

variable {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  {z₀ Y₀ G₀ : F₀} {β ξ : ℝ}

def gain (z Y G : F₀) :=
  4 * (⟪z-Y,G⟫_ℂ).re - 2 * ‖G‖^2

lemma gain_le (z Y G : F₀) : gain z Y G ≤ 2*‖z-Y‖^2 := by
  have p := sq_nonneg ‖(z-Y)-G‖
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex] at p
  rw [gain]
  linarith

lemma spread (outside : 2*‖Y₀‖^2 ≤ t + ‖z₀‖^2 + a)
    (middle : ‖z₀‖^2 ≤ (⟪z₀,Y₀⟫_ℂ).re + c) :
    gain z₀ Y₀ G₀ ≤ t - ‖z₀‖^2 + (a+4*c) := by
  apply (gain_le ..).trans
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
  linarith only [outside,middle]

lemma scored (g : 0 ≤ δ)
    (middle : ‖z₀‖^2 ≤ (⟪z₀,Y₀⟫_ℂ).re + c)
    (score : ‖z₀‖^2 ≤ (⟪z₀,G₀⟫_ℂ).re + b)
    (cancel : (⟪Y₀,G₀⟫_ℂ).re ≤ L) (variance : δ*‖G₀-z₀‖^2 ≤ ‖z₀‖^2 + η) :
    2*δ*(‖z₀‖^2 - 2*b - 2*c - 2*L - η) ≤
      gain z₀ Y₀ ((δ:ℂ) • (G₀-z₀)) := by
  have d : (⟪Y₀,z₀⟫_ℂ).re = (⟪z₀,Y₀⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  have h : (⟪z₀,z₀⟫_ℂ).re = ‖z₀‖^2 := by simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  rw [gain,norm_smul,inner_smul_right,inner_sub_left,
    inner_sub_right,inner_sub_right]
  simp only [h,Complex.re_ofReal_mul,Complex.sub_re,d,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left middle g,mul_le_mul_of_nonneg_left score g,
    mul_le_mul_of_nonneg_left cancel g,
    mul_le_mul_of_nonneg_left variance g]

#print axioms gain_le
#print axioms spread
#print axioms scored

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
