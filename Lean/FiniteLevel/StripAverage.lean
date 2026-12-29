import StripDates
/-!
# Averaging the translated histories and paying only for occupied dates
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}

lemma slide_read (d : EvenBox N) (β : ℝ) (l j : ℕ) (L : History N) (t : Date N) :
    reading d β l j (translate t L) =
      Seam.probe β l (Seam.witness L) (Seam.pair (seam d) β l ((j:Date N)+t)) := by
  rw [reading,Seam.probe_apply,Seam.probe_apply]
  have h : Continuous (fun U => Seam.witness (translate t L) U *
      (Seam.pair (seam d) β l j U:ℂ)) :=
    (Seam.witness (translate t L)).continuous.mul
      (Complex.continuous_ofReal.comp (Seam.pair (seam d) β l j).continuous)
  rw [same_expectation (slide_law (move N t)) (fun U => density_slide _ U β l) _ h]
  apply congrArg (expectation _ _)
  funext U
  refine congrArg₂ (· * ·) (arrived t L U) ?_
  exact congrArg (fun F : Seam.Test N => (F U:ℂ)) (Seam.turn_pair (seam d) t j β l)

def correlation (N : Shape) (β : ℝ) (l : ℕ) (L : History N) :=
  Seam.probe β l (Seam.witness L) (Seam.total N β l)

lemma averaged (d : EvenBox N) (β : ℝ) (l j : ℕ) (L : History N) :
    ∑ t : Date N, reading d β l j (translate t L) =
      (2*(N 2).val:ℝ) • correlation N β l L := by
  simp only [slide_read]
  have h : ∑ t : Date N, Seam.pair (seam d) β l ((j:Date N)+t) =
      ∑ t, Seam.pair (seam d) β l t :=
    Equiv.sum_comp (Equiv.addLeft (j:Date N)) (Seam.pair (seam d) β l)
  rw [← map_sum,h,Seam.all_pairs,map_smul]
  rfl

theorem price_bound (d : EvenBox N) (β : ℝ) (l j r : ℕ) (L : History N)
    (b : 0 ≤ C) (v : 0 ≤ δ) (z : ∀ A : History N, ‖reading d β l j A‖ ≤ C)
    (p : ∀ A : History N, behind r A → ‖reading d β l j A‖ ≤ δ) :
    2 * (N 2).val * ‖correlation N β l L‖ ≤ (N 2).val * δ +
      (dates L).card * (r+1:ℝ) * C := by
  have a (t : Date N) : ‖reading d β l j (translate t L)‖ ≤
      δ + (if t ∈ collisions r L then C else 0) := by
    split
    · exact (z _).trans (le_add_of_nonneg_left v)
    next h => rw [add_zero]; exact p _ (clear h)
  have h := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) fun i _ => a i)
  rw [averaged,_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),sum_add_distrib,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,← sum_filter] at h
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast count_bad r L) b))

#print axioms slide_read
#print axioms averaged
#print axioms price_bound

end YMCS.Marked.FiniteLevel.Flow.Strips
