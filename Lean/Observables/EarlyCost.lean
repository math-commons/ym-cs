import EarlyFine

/-!
# Testing a later matrix at an earlier thermal mean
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

def Delayed (H : Strip.Cutoff.Panel) (r m n : ℕ) (B : ℝ) :=
  warm H ∧ B ≤ m ∧ ∃ P : Matrix H.J H.J ℂ, Effect H P r ∧
    B*mean H m*norm2 (work H n P) ≤ Average.cost H m (work H n P)

lemma cost_ratio (d : Effect H P₀ r) (i : 0 < m) :
    B * mean H m * norm2 (work H n P₀) ≤ Average.cost H m (work H n P₀) ↔
    moment H (1-P₀) (n+n+1) ≤ target m B * mean H m * moment H (1-P₀) (n+n) := by
  have z : 0 < (m:ℝ) := by exact_mod_cast i
  rw [Average.cost,norm_work d,pair_work d]
  conv => rhs; rw [← mul_le_mul_iff_right₀ z]
  unfold target
  field_simp
  constructor <;> intro g <;> nlinarith

theorem delay (i : 0 < m) (h : Margin H r m B) (n : ℕ) : Delayed H r m n B := by
  obtain ⟨p,j,u⟩ := h
  refine ⟨p,j,kept H r,effect H r,(cost_ratio (effect H r) i).mpr
    ((kept_ratio H r (n+n)).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (u.lower (mul_nonneg (target_nn i j) (mean_pos p i).le))
    (Average.nn (effect H r).other _)

lemma allowance (p : warm H) (i : 0 < m) (u : m ≤ n) (w : B ≤ m)
    (a : D*m ≤ B*n) :
    D ≤ n ∧ target m B * mean H m ≤ target n D * mean H n := by
  have y : 0 < (m:ℝ) := by exact_mod_cast i
  have z : 0 < (n:ℝ) := by exact_mod_cast i.trans_le u
  have q : target m B ≤ target n D :=
    sub_le_sub_left ((div_le_div_iff₀ z y).mpr a) _
  exact ⟨le_of_mul_le_mul_right (a.trans ((mul_le_mul_of_nonneg_right w z.le).trans_eq
    (mul_comm ..))) y,
    mul_le_mul q (increasing p i u) (mean_pos p i).le ((target_nn i w).trans q)⟩

theorem Delayed.budget (h : Delayed H r m n B) (i : 0 < m) (u : m ≤ n)
    (a : D*m ≤ B*n) : Budget H r n D := by
  obtain ⟨p,j,P,d,y⟩ := h
  obtain ⟨o,v⟩ := allowance p i u j a
  exact ⟨p,o,P,d,(cost_iff d (i.trans_le u)).mpr
    (((cost_ratio d i).mp y).trans (mul_le_mul_of_nonneg_right v (Average.nn d.other _)))⟩

#print axioms cost_ratio
#print axioms delay
#print axioms allowance
#print axioms Delayed.budget

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
