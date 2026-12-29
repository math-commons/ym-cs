import EarlyExact
import AverageCenter
import AverageSlice

/-!
# One Poisson calculation or one lifted slice for the delayed criterion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Early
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


open Average Adjacent
open Slab.AlongTime.Window (maximum)
variable {T₁ : Tower α prices g₂ k R 2 2} {J : ℕ → ℕ}
variable {D₀ : Matrix H.J H.J ℂ → κ → ℝ}

theorem poisson (d : Effect H P₀ r) (p : warm H) (j : B ≤ m)
    (eq : W₁ = work H n P₀) {Y U : Matrix H.J H.J ℂ}
    (g : 0 ≤ γ) (green : pairing W₁ Y ≤ channels D₀ W₁ U + a)
    (curv : γ * channels D₀ U U ≤ norm2 Y + c)
    (error : norm2 (W₁-Y) + 2*a + c ≤ η * norm2 W₁)
    (high : channels D₀ W₁ W₁ ≤ t * norm2 W₁ + β * Average.cost H m W₁)
    (pos : 0 < β) (rate : t + β * (B*mean H m) ≤ γ*(1-η)) :
    Delayed H r m n B := by
  refine ⟨p,j,P₀,d,?_⟩
  rw [← eq]
  apply le_of_mul_le_mul_left _ pos
  linarith only [Average.curvature D₀ g green curv error,high,
    mul_le_mul_of_nonneg_right rate (norm_nn W₁)]

theorem centered (d : Effect H P₀ r) (p : warm H) (j : B ≤ ((m+m:ℕ):ℝ))
    (i : 0 < m) (eq : W₁ = work H n P₀) {Y U : Matrix H.J H.J ℂ}
    (g : 0 ≤ γ) (green : pairing W₁ Y ≤ channels D₀ W₁ U + b)
    (curv : γ * channels D₀ U U ≤ norm2 Y + u)
    (error : norm2 (W₁-Y) + 2*b + u ≤ η * norm2 W₁)
    (ref : Average.shift H t a (H.T^m) ≤ c*norm2 (H.T^m))
    (high : channels D₀ W₁ W₁ ≤ Average.shift H t a W₁)
    (pos : 0 < a) (rate : a*(B*mean H (m+m)) ≤ ((m+m:ℕ):ℝ)*(γ*(1-η)-c)) :
    Delayed H r (m+m) n B := by
  refine ⟨p,j,P₀,d,?_⟩
  rw [← eq]
  exact Average.cancel p i pos ref ((Average.curvature D₀ g green curv error).trans high) rate

theorem noisy (d : Effect H P₀ r) (p : warm H) (j : B ≤ m)
    (eq : W₁ = work H n P₀) (lift : pairing W₁ (H.T*W₁) = ‖z₀‖^2)
    (ref : t = mean H m * norm2 W₁)
    (outside : 2*‖Y₀‖^2 ≤ t + ‖z₀‖^2 + a)
    (middle : ‖z₀‖^2 ≤ (⟪z₀,Y₀⟫_ℂ).re + c)
    (g : 0 ≤ δ) (score : ‖z₀‖^2 ≤ (⟪z₀,G₀⟫_ℂ).re + b)
    (cancel : (⟪Y₀,G₀⟫_ℂ).re ≤ L) (variance : δ*‖G₀-z₀‖^2 ≤ ‖z₀‖^2 + η)
    (rate : (m:ℝ)*(a+4*c+2*δ*(2*b+2*c+2*L+η)) ≤ (2*δ*(m-B)-B)*t) :
    Delayed H r m n B := by
  refine ⟨p,j,P₀,d,?_⟩
  rw [← eq,Average.cost,lift,mul_assoc,← ref]
  have h := Average.spread (G₀:=((δ:ℂ) • (G₀-z₀))) outside middle
  have x := Average.scored g middle score cancel variance
  exact Average.sharp g (by linarith only [x,h]) rate

#print axioms poisson
#print axioms centered
#print axioms noisy

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
