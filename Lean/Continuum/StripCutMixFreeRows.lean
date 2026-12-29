import StripCutMixEncode
/-! Keep both row and column estimates at the polynomial transfer step. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : ℕ → Tests α R x y}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

def flipEntry (P : MatrixEntries) : MatrixEntries := fun a => P a.swap

def TwoSided (P : MatrixEntries) (C : ℝ) := Bounded P C ∧ Bounded (flipEntry P) C

lemma transmit_two {P : WilsonSlice.Mat H.J} (p : P.PosSemidef) (q : (H.T-P).PosSemidef) :
    TwoSided (transmit H P) 1 := by
  have l : (rotate H P).IsHermitian := by
    unfold rotate
    exact (p.conjTranspose_mul_mul_same _).isHermitian
  have m (i j : ℕ) : ‖flipEntry (transmit H P) (i,j)‖ = ‖transmit H P (i,j)‖ := by
    simp only [flipEntry,transmit,Prod.swap_prod_mk,norm_div,block]
    by_cases a : i < Fintype.card H.J <;> by_cases b : j < Fintype.card H.J <;> simp [a,b]
    apply congrArg (fun x => x / |raw H 0|)
    exact (norm_star _).symm.trans (congrArg norm (l.apply _ _))
  have v := transmit_bound p q
  refine ⟨v,?_⟩
  unfold Bounded Columns
  simp_rw [m]
  exact v

theorem Realizes.two_entries (e : Realizes H β k A B j) (l : Reads H β k A B j)
    (U : ℕ → SliceTest A B) :
    ∃ P : ℕ → WilsonSlice.Mat H.J, (∀ i, TwoSided (transmit H (P i)) 1) ∧
    ∀ m n : ℕ, (fun i r => approxEntry β k j (U i) (U r) m n) = kernel H k P (m+1) (n+1) := by
  obtain ⟨P,h,d⟩ := e
  refine ⟨P ∘ U,fun i => transmit_two (h _).1 (h _).2,?_⟩
  intro m n
  funext i r
  rw [approxEntry,kernel,l _ (positive_height _ _),Complex.ofReal_re,Function.comp_apply,
    Function.comp_apply,d]

theorem Admissible.two_encode (s : Admissible T) (p : ∀ i, 0 < α i) (q : 0 < g)
    (r : 0 < R) (U : ℕ → Tests α R x y) :
    ∃ P : ℕ → ℕ → MatrixEntries, (∀ l i, TwoSided (P l i) 1) ∧
    ∀ i m n D z, form D z (draft T U i m n) =
      (normalized (T.list i) (mix D (orient k ∘ z) (fun l => P l i))
        (circumference α R i m n) (duration α R i m) (duration α R i n) : ℂ) := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose P h f using fun i => (s.test i).two_entries (T.read i) (fun l => U l i)
  refine ⟨fun l i => transmit (T.panel i) (P i l),fun l i => h i l,?_⟩
  intro i m n D z
  unfold draft
  rw [f i,kernel_form,Tower.list,circumference,duration,duration,← transmit_sum,
    Reads.ratio (b i) (T.read i) (div_pos (p i) r)]


end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
