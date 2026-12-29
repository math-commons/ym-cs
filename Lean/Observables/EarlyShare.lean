import EarlyCost

/-!
# A fixed positive integrated deficit gives an explicit trace share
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

lemma budgeted (d : Effect H P₀ r) (m : ℕ) :
    moment H P₀ m ≤ (r:ℝ) * maximum H m := by
  have e : moment H P₀ 0 ≤ r := by simpa [Average.moment] using d.budget
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (pow_nonneg (raw_nn ..) _))
  rw [weighted,weighted,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((basis H).nn i) (Band.beyond (by simp [Band.first])) _)
    (Complex.nonneg_iff.mp (d.pos.conjTranspose_mul_mul_same (basis H).U).diag_nonneg).1

def cap (r : ℕ) (B : ℝ) := (r:ℝ)/(1-exp (-B))

lemma left_pos (b : 0 < B) : 0 < 1-exp (-B) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr b))

lemma cap_nn (r : ℕ) (b : 0 < B) : 0 ≤ cap r B :=
  div_nonneg (Nat.cast_nonneg _) (left_pos b).le

theorem share (h : Budget H r m B) (i : 0 < m) (b : 0 < B) :
    Thin.Share H (m+m) (cap r B) := by
  obtain ⟨p,j,P,d,w⟩ := h
  have z := add_pos i i
  apply (Thin.share_iff (cap_nn r b) z (pow_pos p _)).mpr
  change total H (m+m) ≤ _
  rw [cap,div_mul_eq_mul_div,le_div_iff₀ (left_pos b),mul_comm]
  exact (capture d p i (target_nn i j) (target_pow i j)
    ((cost_iff d i).mp w)).trans (budgeted d _)

lemma enough_cap (b : 0 < B) (e : log (r+1:ℝ) < B) : cap r B < (r:ℝ)+1 := by
  rw [cap,div_lt_iff₀ (left_pos b),exp_neg]
  have h := (log_lt_iff_lt_exp (by positivity : (0:ℝ)<r+1)).mp e
  have y := exp_pos B
  field_simp
  nlinarith

#print axioms budgeted
#print axioms left_pos
#print axioms cap_nn
#print axioms share
#print axioms enough_cap

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
