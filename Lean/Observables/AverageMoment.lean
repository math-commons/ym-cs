import GibbsSlice
import CutBand

/-!
# Monotonicity for a single complementary thermal trace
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

def moment (H : Strip.Cutoff.Panel) (Q : Matrix H.J H.J ℂ) (m : ℕ) :=
  (Q * H.T^m).trace.re

lemma weighted (H : Strip.Cutoff.Panel) (Q : Matrix H.J H.J ℂ) (m : ℕ) :
    moment H Q m = ∑ j, (((basis H).Uᴴ * Q * (basis H).U) j j).re * (basis H).e j^m := by
  rw [moment,trace_mul_comm,YMCS.Marked.XJ.Match.Cross.Gram.Board.trace_basis (basis H)]
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma nn (a : Q₁.PosSemidef) (m : ℕ) : 0 ≤ moment H Q₁ m := by
  rw [weighted]
  exact sum_nonneg fun i _ => mul_nonneg
    (Complex.nonneg_iff.mp (a.conjTranspose_mul_mul_same (basis H).U).diag_nonneg).1
    (pow_nonneg ((basis H).nn _) _)

lemma complement (H : Strip.Cutoff.Panel) (P : Matrix H.J H.J ℂ) (m : ℕ) :
    moment H (1-P) m = total H m - moment H P m := by
  rw [moment,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  rfl

lemma product (H : Strip.Cutoff.Panel) (Q : Matrix H.J H.J ℂ) (m n : ℕ) :
    let u := fun j => (((basis H).Uᴴ * Q * (basis H).U) j j).re
    let x := (basis H).e
    ∑ i, ∑ j, (u i * u j) * (x i^m*x j^n + x j^m*x i^n) =
      2*(moment H Q m * moment H Q n) := by
  dsimp only
  rw [weighted,weighted,two_mul]
  simp_rw [mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [sum_comm,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

#print axioms weighted
#print axioms nn
#print axioms complement
#print axioms product

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
