import AverageNoise

/-!
# Two-boundary costs on a single lifted half-step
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

lemma sharp (g : 0 ≤ δ)
    (bound : (1+2*δ)*u ≤ t + ξ)
    (rate : (m:ℝ)*ξ ≤ (2*δ*(m-B)-B)*t) :
    B*t ≤ (m:ℝ)*(t-u) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+2*δ)
  linarith only [rate,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) m)]

theorem lifted (d : Effect H P₀ r) (p : warm H) (j : B ≤ m)
    (eq : W₁ = work H m P₀) (lift : pairing W₁ (H.T*W₁) = ‖z₀‖^2)
    (ref : t = mean H m * norm2 W₁)
    (outside : 2*‖Y₀‖^2 ≤ t + ‖z₀‖^2 + a)
    (middle : ‖z₀‖^2 ≤ (⟪z₀,Y₀⟫_ℂ).re + c)
    (g : 0 ≤ δ) (weight : 2*δ*‖z₀‖^2 + a + 4*c ≤ gain z₀ Y₀ G₀ + ξ)
    (rate : (m:ℝ)*ξ ≤ (2*δ*(m-B)-B)*t) : Budget H r m B := by
  refine ⟨p,j,P₀,d,?_⟩
  rw [← eq,cost,lift,mul_assoc,← ref]
  exact sharp g (by linarith only [weight,spread (G₀:=G₀) outside middle]) rate

theorem noisy (d : Effect H P₀ r) (p : warm H) (j : B ≤ m)
    (eq : W₁ = work H m P₀) (lift : pairing W₁ (H.T*W₁) = ‖z₀‖^2)
    (ref : t = mean H m * norm2 W₁)
    (outside : 2*‖Y₀‖^2 ≤ t + ‖z₀‖^2 + a)
    (middle : ‖z₀‖^2 ≤ (⟪z₀,Y₀⟫_ℂ).re + c)
    (g : 0 ≤ δ) (score : ‖z₀‖^2 ≤ (⟪z₀,G₀⟫_ℂ).re + b)
    (cancel : (⟪Y₀,G₀⟫_ℂ).re ≤ L) (variance : δ*‖G₀-z₀‖^2 ≤ ‖z₀‖^2 + η)
    (rate : (m:ℝ)*(a+4*c+2*δ*(2*b+2*c+2*L+η)) ≤ (2*δ*(m-B)-B)*t) :
    Budget H r m B :=
  lifted d p j eq lift ref outside middle g (G₀:=((δ:ℂ) • (G₀-z₀)))
    (by linarith only [scored g middle score cancel variance]) rate

#print axioms sharp
#print axioms lifted
#print axioms noisy

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
