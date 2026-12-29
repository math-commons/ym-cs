import RectangleExact
import BandMinMax
import CutOperator

/-!
# One-step transfer measured against its own thermal mean
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs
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

def total (H : Strip.Cutoff.Panel) (m : ℕ) := (H.T^m).trace.re

def mean (H : Strip.Cutoff.Panel) (m : ℕ) := total H (m+1)/total H m

def warm (H : Strip.Cutoff.Panel) := 0 < Strip.Cutoff.raw H 0

lemma sum (H : Strip.Cutoff.Panel) (m : ℕ) :
    total H m = ∑ i, (basis H).e i ^ m := by
  rw [total,(basis H).trace,Complex.ofReal_re]

lemma total_pos (p : warm H) (i : 0 < m) : 0 < total H m :=
  (pow_pos p m).trans_le ((raw_sum H i).summable.le_tsum 0
    (fun j _ => pow_nonneg (raw_nn H j) m) |>.trans_eq (raw_sum H i).tsum_eq)

lemma mean_pos (p : warm H) (i : 0 < m) : 0 < mean H m :=
  div_pos (total_pos p (Nat.succ_pos _)) (total_pos p i)

lemma step (p : warm H) (i : 0 < m) : total H (m+1) = mean H m * total H m := by
  rw [mean,div_mul_cancel₀ _ (total_pos p i).ne']

lemma pair (i : 0 ≤ x) (k : 0 ≤ y) (h : m ≤ n) :
    x^(m+1)*y^n + y^(m+1)*x^n ≤ x^m*y^(n+1) + y^m*x^(n+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have g : 0 ≤ (x-y)*(x^d-y^d) := by
    rcases le_total x y with b|b
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr b)
        (sub_nonpos.mpr (pow_le_pow_left₀ i b _))
    exact mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (pow_le_pow_left₀ k b _))
  have w := mul_nonneg (mul_nonneg (pow_nonneg i m) (pow_nonneg k m)) g
  simp only [pow_succ,pow_add]
  linarith only [w]

#print axioms sum
#print axioms total_pos
#print axioms mean_pos
#print axioms step
#print axioms pair

end YMCS.Five.Exterior.OneSquare.Gibbs
