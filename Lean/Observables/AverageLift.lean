import AverageSlice

/-!
# An explicit lift for the positive signed transfer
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

def vector (W : Matrix I I ℂ) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun i => W i.2 i.1

lemma vector_sq (W : Matrix I I ℂ) : norm2 W = ‖vector W‖^2 := by
  rw [norm2,pairing,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [vector,WithLp.ofLp_toLp,Matrix.trace,diag_apply,Matrix.mul_apply,
    conjTranspose_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ((conj (W j i)) * W j i).re = _
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

def middle (H : Strip.Cutoff.Panel) (W : Matrix H.J H.J ℂ) :=
  vector ((CFC.sqrt H.T)ᴴ * W)

lemma lift (H : Strip.Cutoff.Panel) (W : Matrix H.J H.J ℂ) :
    pairing W (H.T*W) = ‖middle H W‖^2 := by
  rw [middle,← vector_sq,norm2,pairing,pairing,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt H.T),
    root (H:=H) H.positive]

theorem exact_slice (d : Effect H P₀ r) (p : warm H) (j : B ≤ m)
    (eq : W₁ = work H m P₀)
    {G Y : EuclideanSpace ℂ (H.J × H.J)}
    (slice : Slice (middle H W₁) G Y (mean H m * norm2 W₁) δ)
    (o : 0 < δ) (k : δ ≤ 1) (a : 2*δ*m ≥ (1+δ)*B) (i : 0 < m) :
    Budget H r m B := by
  refine ⟨p,j,P₀,d,?_⟩
  rw [← eq,cost,lift]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+δ)
  linarith only [mul_le_mul_of_nonneg_left (slice.contract o k) (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right a (mul_nonneg (mean_pos p i).le (norm_nn W₁))]

#print axioms vector_sq
#print axioms lift
#print axioms exact_slice

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
