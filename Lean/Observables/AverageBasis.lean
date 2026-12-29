import AverageEffect

/-!
# The first r eigenvectors give an admissible effect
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

def mask (H : Strip.Cutoff.Panel) (r : ℕ) :=
  diagonal (fun i : H.J => if i ∈ Band.first H r then (1:ℂ) else 0)

def kept (H : Strip.Cutoff.Panel) (r : ℕ) :=
  (basis H).U * mask H r * (basis H).Uᴴ

lemma mask_other (H : Strip.Cutoff.Panel) (r : ℕ) :
    1 - mask H r = diagonal (fun i : H.J => if i ∈ Band.first H r then (0:ℂ) else 1) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [mask,Matrix.sub_apply,one_apply_eq,diagonal_apply_eq]
    split <;> simp
  simp [mask,e]

lemma other (H : Strip.Cutoff.Panel) (r : ℕ) :
    1 - kept H r = (basis H).U * (1-mask H r) * (basis H).Uᴴ := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,(basis H).right]
  rfl

theorem effect (H : Strip.Cutoff.Panel) (r : ℕ) : Effect H (kept H r) r := by
  have a : (mask H r).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    split <;> simp
  have b : (1-mask H r).PosSemidef := by
    rw [mask_other]
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    split <;> simp
  refine ⟨a.mul_mul_conjTranspose_same _,by rw [other]; exact b.mul_mul_conjTranspose_same _,?_⟩
  rw [kept,trace_mul_cycle,(basis H).left,Matrix.one_mul,mask,trace_diagonal]
  have e := Gibbs.head_rank H r
  simpa using e

#print axioms mask_other
#print axioms other
#print axioms effect

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
