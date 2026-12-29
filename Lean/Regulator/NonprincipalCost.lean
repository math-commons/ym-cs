import ShiftedLift

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

def central : Index := (0,0,0)

lemma away_idx (hm : m ≠ central) : ∃ i, idx m i ≠ 0 := by
  by_contra! e
  exact hm (Prod.ext (e 0) (Prod.ext (e 1) (e 2)))

lemma lower_mode (hm : m ≠ central) {v : Modes} (a : Chart l.val m v) :
    (1:ℝ)/16 ≤ (l.val:ℝ)^2 * ‖omega v‖ := by
  rcases a with ⟨_,f⟩|a
  · exact (hm f).elim
  have h := away_idx hm
  have e := (denominator _ v a h).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_mul,norm_pow,Complex.norm_natCast] at e
  refine le_trans (div_le_div_of_nonneg_right ?_ (by norm_num)) e
  obtain ⟨i,p⟩ := h
  have b : (1:ℝ) ≤ |(idx m i:ℝ)| := by exact_mod_cast Int.one_le_abs p
  refine le_trans ?_ (single_le_sum (f := fun j => (idx m j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  simpa using pow_le_pow_left₀ (by norm_num) b 2

lemma off_pole (hm : m ≠ central) {v : Modes} (a : Chart l.val m v) :
    omega v ≠ 0 := by
  intro h
  have e := lower_mode hm a
  rw [h,norm_zero,mul_zero] at e
  norm_num at e

def other (l : ℕ+) (q : Mode M) := (actual l q).labels.erase central

def bareTail (l : ℕ+) (q : Mode M) (k i : Axis) (z : ℂ) :=
  ∑ m ∈ other l q, IntervalSymbol.symbol l.val (line l q k m z) i *
    IntervalSymbol.symbol l.val (fun j => -line l q k m z j) i * (omega (line l q k m z))⁻¹

theorem other_bound (l : ℕ+) (q : Mode M) (k i : Axis) (hz : ‖z‖ ≤ 1/16) :
    ‖bareTail l q k i z‖ ≤ 27 * (16 * A^2) := by
  have n : (0:ℝ) < l.val := by positivity
  have t (m) (hm : m ∈ other l q) :
      ‖IntervalSymbol.symbol l.val (line l q k m z) i * IntervalSymbol.symbol l.val (fun j => -line l q k m z j) i *
        (omega (line l q k m z))⁻¹‖ ≤ (16 * A^2) * W m := by
    obtain ⟨b,e⟩ := mem_erase.mp hm
    have g := shifted_chart l q k hz e
    have j := lower_mode b g
    have u := norm_pos_iff.mpr (off_pole b g)
    have c : ‖omega (line l q k m z)‖⁻¹ ≤ 16*(l.val:ℝ)^2 := by
      rw [← one_div,div_le_iff₀ u]
      linarith
    rw [norm_mul,norm_inv]
    refine (mul_le_mul (pair_le _ _ i g) c (inv_nonneg.mpr u.le)
      ((norm_nonneg _).trans (pair_le _ _ i g))).trans_eq ?_
    field_simp
  refine (norm_sum_le_of_le (other l q) t).trans ?_
  rw [← mul_sum,mul_comm (27:ℝ)]
  exact mul_le_mul_of_nonneg_left (Aliases.cube _) (by positivity)

end
end YMCS.Torus.Schur.Window
