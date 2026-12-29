import AverageCompare

/-!
# Removing a common energy shift with the half-time amplitude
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

def shift (H : Strip.Cutoff.Panel) (t a : ℝ) (W : Matrix H.J H.J ℂ) :=
  t*norm2 W - a*pairing W (H.T*W)

lemma center (p : warm H) (i : 0 < n) :
    pairing (H.T^n) (H.T * H.T^n) = mean H (n+n) * norm2 (H.T^n) := by
  rw [pairing,norm2,pairing,(H.positive.pow n).1.eq,← pow_succ',← pow_add,← pow_add,
    show n+(n+1)=n+n+1 by omega]
  exact step p (by omega)

lemma center_pos (p : warm H) (i : 0 < n) : 0 < norm2 (H.T^n) := by
  rw [norm2,pairing,(H.positive.pow n).1.eq,← pow_add]
  exact total_pos p (by omega)

lemma offset (p : warm H) (i : 0 < n)
    (ref : shift H t a (H.T^n) ≤ c*norm2 (H.T^n)) :
    t - a*mean H (n+n) ≤ c := by
  apply le_of_mul_le_mul_right _ (center_pos p i)
  rw [shift,center p i] at ref
  linarith only [ref]

theorem cancel (p : warm H) (i : 0 < n) (j : 0 < a)
    (ref : shift H t a (H.T^n) ≤ c*norm2 (H.T^n))
    (base : q * norm2 W₁ ≤ shift H t a W₁)
    (rate : a*(B*mean H (n+n)) ≤ ((n+n:ℕ):ℝ)*(q-c)) :
    B * mean H (n+n) * norm2 W₁ ≤ cost H (n+n) W₁ := by
  have h := mul_le_mul_of_nonneg_right (offset p i ref) (norm_nn W₁)
  rw [shift] at base
  have d : (q-c)*norm2 W₁ ≤ a * (mean H (n+n) * norm2 W₁ - pairing W₁ (H.T*W₁)) := by
    linarith only [base,h]
  apply le_of_mul_le_mul_left _ j
  rw [cost]
  linarith only [mul_le_mul_of_nonneg_right rate (norm_nn W₁),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) (n+n))]

#print axioms center
#print axioms center_pos
#print axioms offset
#print axioms cancel

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
