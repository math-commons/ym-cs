import AverageMoment

/-!
# A later weighted contraction controls an entire earlier interval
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

lemma monotone (a : Q₁.PosSemidef) (b : m ≤ n) :
    moment H Q₁ (m+1) * moment H Q₁ n ≤ moment H Q₁ m * moment H Q₁ (n+1) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← product,← product]
  have p (i : H.J) : 0 ≤ (((basis H).Uᴴ * Q₁ * (basis H).U) i i).re :=
    (Complex.nonneg_iff.mp (a.conjTranspose_mul_mul_same (basis H).U).diag_nonneg).1
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (pair ((basis H).nn i) ((basis H).nn j) b) (mul_nonneg (p i) (p j))

lemma earlier (a : Q₁.PosSemidef) (p : 0 < moment H Q₁ n)
    (g : moment H Q₁ (n+1) ≤ q * moment H Q₁ n) (b : m ≤ n) :
    moment H Q₁ (m+1) ≤ q * moment H Q₁ m := by
  apply le_of_mul_le_mul_right _ p
  rw [mul_comm q,mul_assoc]
  exact (monotone a b).trans (mul_le_mul_of_nonneg_left g (nn a _))

lemma iterate (a : Q₁.PosSemidef) (p : 0 < moment H Q₁ n)
    (g : moment H Q₁ (n+1) ≤ q * moment H Q₁ n) (o : 0 ≤ q) (b : m+j ≤ n) :
    moment H Q₁ (m+j) ≤ q^j * moment H Q₁ m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact (earlier a p g (by omega)).trans (mul_le_mul_of_nonneg_left (ih (by omega)) o)

theorem advance (a : Q₁.PosSemidef) (o : 0 ≤ q)
    (g : moment H Q₁ (m+n+1) ≤ q * moment H Q₁ (m+n)) :
    moment H Q₁ (m+n) ≤ q^n * moment H Q₁ m := by
  rcases (nn a (m+n)).eq_or_lt with b|b
  · rw [← b]
    exact mul_nonneg (pow_nonneg o _) (nn a _)
  exact iterate a b g o le_rfl

#print axioms monotone
#print axioms earlier
#print axioms iterate
#print axioms advance

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
