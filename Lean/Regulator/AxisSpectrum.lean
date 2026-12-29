import TorusAbsolute
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}

/-- Half, full and stretched lengths with common vacuum convention. -/
structure AxisSpectrum (h x z r : ℝ) where
  I : Type
  weight : I → ℝ
  grow : 1 ≤ r
  nn : ∀ i, 0 ≤ weight i
  half : HasSum weight h
  base : HasSum (fun i => (weight i)^2) x
  longer : HasSum (fun i => ((weight i)^2)^r) z

namespace AxisSpectrum
variable {h x z r : ℝ} (y : AxisSpectrum h x z r)

include y in
lemma upper (b : 0 < x) : z ≤ x^r := by
  have a := zero_lt_one.trans_le y.grow
  have g : ∀ i, ((y.weight i)^2)^r ≤ (y.weight i)^2*x^(r-1) := by
    intro i
    have j := le_hasSum y.base i (fun k _ => sq_nonneg _)
    have t := rpow_le_rpow (sq_nonneg _) j (sub_nonneg.mpr y.grow)
    apply le_trans _ (mul_le_mul_of_nonneg_left t (sq_nonneg _))
    have w : 1+(r-1) = r := by ring
    have v := rpow_add' (sq_nonneg (y.weight i)) (show 1+(r-1) ≠ 0 by linarith)
    rw [w,rpow_one] at v
    exact v.le
  refine (hasSum_le g y.longer (y.base.mul_right _)).trans_eq ?_
  rw [rpow_sub_one b.ne',mul_div_cancel₀ _ b.ne']

include y in
theorem stretch (b : 0 < x) :
    0 < h ∧ 0 < z ∧ 2*log x-2*log h ≤ log z/r ∧ log z/r ≤ log x := by
  have a := zero_lt_one.trans_le y.grow
  have w : 0 < 2*r := by positivity
  have s := y.longer.nonneg (fun i => rpow_nonneg (sq_nonneg _) _)
  have m : ∀ i, y.weight i ^ 2 ≤ y.weight i * z^((2*r)⁻¹) := by
    intro i
    have j := le_hasSum y.longer i (fun k _ => rpow_nonneg (sq_nonneg _) _)
    have f : y.weight i ^ (2*r) ≤ z := by
      rw [rpow_mul (y.nn i),rpow_two]; exact j
    have g := rpow_le_rpow (rpow_nonneg (y.nn i) _) f (inv_nonneg.mpr w.le)
    rw [rpow_rpow_inv (y.nn i) w.ne'] at g
    rw [sq]
    exact mul_le_mul_of_nonneg_left g (y.nn i)
  have k := hasSum_le m y.base (y.half.mul_right _)
  have t := pos_of_mul_pos_left (b.trans_le k) (rpow_nonneg s _)
  have v : 0 < z := by
    refine s.lt_of_ne ?_
    intro d
    rw [← d,zero_rpow (inv_ne_zero w.ne'),mul_zero] at k
    exact b.not_ge k
  have l := log_le_log b k
  rw [log_mul t.ne' (by positivity),log_rpow v] at l
  have j := log_le_log v (y.upper b)
  rw [log_rpow b] at j
  refine ⟨t,v,?_,(div_le_iff₀ a).mpr (by linarith only [j])⟩
  have u : (2*r)⁻¹ * log z = (log z/r)/2 := by field_simp
  linarith only [l,u]

end AxisSpectrum

end
end YMCS.Torus.Vacuum.Forest
