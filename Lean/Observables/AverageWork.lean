import AverageColumn

/-!
# Reducing a scaled deficit to the energy of one thermal matrix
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

def cost (H : Strip.Cutoff.Panel) (m : ℕ) (Z : Matrix H.J H.J ℂ) :=
  (m:ℝ) * (mean H m * norm2 Z - pairing Z (H.T * Z))

def work (H : Strip.Cutoff.Panel) (m : ℕ) (P : Matrix H.J H.J ℂ) :=
  amplitude H m (CFC.sqrt (1-P))

lemma norm_work (d : Effect H P₀ r) (m : ℕ) :
    norm2 (work H m P₀) = moment H (1-P₀) (m+m) := by
  rw [work,square,root d.other]

lemma pair_work (d : Effect H P₀ r) (m : ℕ) :
    pairing (work H m P₀) (H.T * work H m P₀) = moment H (1-P₀) (m+m+1) := by
  rw [work,next,root d.other]

lemma cost_iff (d : Effect H P₀ r) (i : 0 < m) :
    B * mean H m * norm2 (work H m P₀) ≤ cost H m (work H m P₀) ↔
    moment H (1-P₀) (m+m+1) ≤ target m B * mean H m * moment H (1-P₀) (m+m) := by
  have z : 0 < (m:ℝ) := by exact_mod_cast i
  rw [cost,norm_work d,pair_work d]
  conv => rhs; rw [← mul_le_mul_iff_right₀ z]
  unfold target
  field_simp
  constructor <;> intro g <;> nlinarith

theorem test (d : Effect H P₀ r) (p : warm H) (i : 0 < m) (j : B ≤ m)
    (c : B * mean H m * norm2 (work H m P₀) ≤ cost H m (work H m P₀)) :
    Test H r m (exp (-B)) :=
  ⟨p,P₀,d,_,target_nn i j,target_pow i j,(cost_iff d i).mp c⟩

#print axioms norm_work
#print axioms pair_work
#print axioms cost_iff
#print axioms test

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
