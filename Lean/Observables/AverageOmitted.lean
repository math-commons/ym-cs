import AverageBasis

/-!
# The complementary average is bounded by the first omitted weight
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

lemma diagonalized (H : Strip.Cutoff.Panel) (r n : ℕ) :
    moment H (1-kept H r) n =
      ∑ i, if i ∈ Band.first H r then (0:ℝ) else (basis H).e i ^ n := by
  have a := (basis H).left
  rw [weighted,other,← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.one_mul,
    Matrix.mul_assoc,a,Matrix.mul_one,mask_other]
  refine sum_congr rfl fun i _ => ?_
  rw [diagonal_apply_eq]
  split <;> simp

lemma kept_ratio (H : Strip.Cutoff.Panel) (r n : ℕ) :
    moment H (1-kept H r) (n+1) ≤ Strip.Cutoff.raw H r * moment H (1-kept H r) n := by
  rw [diagonalized,diagonalized,mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · simp
  next b =>
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (Band.beyond b) (pow_nonneg ((basis H).nn i) _)

theorem of_check (u : Check H r m ε) (i : 0 < m) : Test H r m ε := by
  obtain ⟨p,q,o,b,g⟩ := u
  refine ⟨p,kept H r,effect H r,q,o,b,(kept_ratio H r (m+m)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (g.lower (mul_nonneg o (mean_pos p i).le))
    (nn (effect H r).other _)

#print axioms diagonalized
#print axioms kept_ratio
#print axioms of_check

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
