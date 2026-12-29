import AverageWork

/-!
# One approximate Green identity and an integrated curvature estimate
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

def channels (D : Matrix I I ℂ → κ → ℝ) (Z U : Matrix I I ℂ) :=
  ∑ i, D Z i * D U i

lemma pairing_comm (Y Z : Matrix I I ℂ) : pairing Y Z = pairing Z Y := by
  have e := trace_conjTranspose (Yᴴ*Z)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at e
  rw [pairing,pairing,e]
  exact (Complex.conj_re _).symm

lemma residual (Y Z : Matrix I I ℂ) :
    norm2 (Z-Y) = norm2 Z - 2*pairing Z Y + norm2 Y := by
  have s := pairing_comm Y Z
  simp only [norm2,pairing,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
    Complex.sub_re] at s ⊢
  linarith

omit [Fintype I] in
lemma green_square (D : Matrix I I ℂ → κ → ℝ) (Z U : Matrix I I ℂ) (γ : ℝ) :
    2*γ * channels D Z U - γ^2 * channels D U U ≤ channels D Z Z := by
  simp only [channels,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (D Z i - γ*D U i)]

theorem curvature (D : Matrix I I ℂ → κ → ℝ)
    (g : 0 ≤ γ) (green : pairing Z Y ≤ channels D Z U₀ + a)
    (curv : γ * channels D U₀ U₀ ≤ norm2 Y + c)
    (error : norm2 (Z-Y) + 2*a + c ≤ η * norm2 Z) :
    γ*(1-η)*norm2 Z ≤ channels D Z Z := by
  rw [residual] at error
  apply le_trans _ (green_square D Z U₀ γ)
  have f : (1-η)*norm2 Z ≤ 2 * channels D Z U₀ - γ * channels D U₀ U₀ := by
    linarith only [green,curv,error]
  linarith only [mul_le_mul_of_nonneg_left f g]

#print axioms pairing_comm
#print axioms residual
#print axioms green_square
#print axioms curvature

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
