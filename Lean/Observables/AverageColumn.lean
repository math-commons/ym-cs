import AverageExact

/-!
# The test uses one matrix amplitude on each panel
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

def pairing (Y Z : Matrix I I ℂ) := (Yᴴ * Z).trace.re

def norm2 (Y : Matrix I I ℂ) := pairing Y Y

def amplitude (H : Strip.Cutoff.Panel) (m : ℕ) (K : Matrix H.J H.J ℂ) :=
  H.T^m * K

lemma norm_nn (Y : Matrix I I ℂ) : 0 ≤ norm2 Y :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

lemma square (H : Strip.Cutoff.Panel) (K : Matrix H.J H.J ℂ) (m : ℕ) :
    norm2 (amplitude H m K) = moment H (K*Kᴴ) (m+m) := by
  rw [norm2,pairing,amplitude,moment,conjTranspose_mul,(H.positive.pow m).1.eq,
    ← Matrix.mul_assoc,trace_mul_cycle,pow_add]
  simp only [Matrix.mul_assoc]

lemma next (H : Strip.Cutoff.Panel) (K : Matrix H.J H.J ℂ) (m : ℕ) :
    pairing (amplitude H m K) (H.T * amplitude H m K) = moment H (K*Kᴴ) (m+m+1) := by
  rw [pairing,amplitude,moment,conjTranspose_mul,(H.positive.pow m).1.eq,
    ← Matrix.mul_assoc H.T,← pow_succ',← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc,← pow_add,add_assoc]

lemma root (a : Q₁.PosSemidef) : CFC.sqrt Q₁ * (CFC.sqrt Q₁)ᴴ = Q₁ := by
  have p : (CFC.sqrt Q₁).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  rw [p.1.eq,← pow_two]
  exact CFC.sq_sqrt Q₁

#print axioms norm_nn
#print axioms square
#print axioms next
#print axioms root

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
