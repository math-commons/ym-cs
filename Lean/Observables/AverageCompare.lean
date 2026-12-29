import AverageGreen

/-!
# A local energy comparison needed only on one matrix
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

variable {D₀ : Matrix H.J H.J ℂ → κ → ℝ}
  {ζ β : ℝ}

lemma compare (eq : W₁ = work H m P₀)
    (low : ζ * norm2 W₁ ≤ channels D₀ W₁ W₁)
    (high : channels D₀ W₁ W₁ ≤ t * norm2 W₁ + β * cost H m W₁)
    (pos : 0 < β) (rate : t + β * (B*mean H m) ≤ ζ) :
    B * mean H m * norm2 (work H m P₀) ≤ cost H m (work H m P₀) := by
  rw [← eq]
  apply le_of_mul_le_mul_left _ pos
  linarith only [low,high,mul_le_mul_of_nonneg_right rate (norm_nn W₁)]

theorem poisson (d : Effect H P₀ r) (p : warm H) (i : 0 < m) (j : B ≤ m)
    (eq : W₁ = work H m P₀) {Y U : Matrix H.J H.J ℂ}
    (g : 0 ≤ γ) (green : pairing W₁ Y ≤ channels D₀ W₁ U + a)
    (curv : γ * channels D₀ U U ≤ norm2 Y + c)
    (error : norm2 (W₁-Y) + 2*a + c ≤ η * norm2 W₁)
    (high : channels D₀ W₁ W₁ ≤ t * norm2 W₁ + β * cost H m W₁)
    (pos : 0 < β) (rate : t + β * (B*mean H m) ≤ γ*(1-η)) :
    Test H r m (exp (-B)) :=
  test d p i j (compare eq (curvature D₀ g green curv error) high pos rate)

#print axioms compare
#print axioms poisson

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
