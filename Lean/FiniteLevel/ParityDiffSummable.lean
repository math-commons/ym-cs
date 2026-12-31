import ParityDiffFourth
import Mathlib.Analysis.PSeries
/-!
# Fourth inverse powers of the folded momentum radius are summable

The product majorant costs two orientations per coordinate and
three copies of a convergent p-series.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

def major (n : ℕ) := ((n:ℝ) ^ ((4:ℝ)/3))⁻¹
def series := ∑' n, major n
lemma major_nn (n : ℕ) : 0 ≤ major n := by unfold major; positivity
lemma major_sum : Summable major := Real.summable_nat_rpow_inv.mpr (by norm_num)
lemma series_nn : 0 ≤ series := tsum_nonneg major_nn

def oneAxis (j : Fin L.val) := major (Shell.radius j + 1)

theorem oneAxis_sum (L : ℕ+) : (∑ j : Fin L.val, oneAxis (L:=L) j) ≤ 2 * series := by
  let f : Fin L.val → ℕ × Bool :=
    fun j => (Shell.radius j + 1, decide (j.val ≤ L.val - j.val))
  have inj : Set.InjOn f (↑(univ : Finset (Fin L.val))) := by
    intro i _ j _ e
    simp only [f,Prod.mk.injEq,Nat.add_right_cancel_iff,decide_eq_decide,Shell.radius] at e
    ext
    omega
  have sub : univ.image f ⊆ range (L.val+2) ×ˢ (univ : Finset Bool) := by
    intro u h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    simp only [mem_product,f,mem_range,mem_univ,and_true,Shell.radius]
    omega
  have eq : (∑ j : Fin L.val, oneAxis (L:=L) j) =
      ∑ u ∈ univ.image f, major u.1 := by rw [sum_image inj]; rfl
  rw [eq]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => major_nn u.1)).trans ?_
  rw [sum_product]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  exact mul_le_mul_of_nonneg_left (major_sum.sum_le_tsum _ (fun i _ => major_nn i)) (by norm_num)

lemma major_anti {m n : ℕ} (p : 0 < m) (h : m ≤ n) : major n ≤ major m := by
  unfold major
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

lemma major_cube (n : ℕ) : major (n+1) ^ 3 = (((n:ℝ) + 1)^4)⁻¹ := by
  rw [major,inv_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma decay_le (i j k : Fin L.val) :
    decay (L:=L) (i,j,k) ≤ oneAxis (L:=L) i * oneAxis (L:=L) j * oneAxis (L:=L) k := by
  rw [decay,← major_cube,pow_succ,pow_two]
  dsimp only [oneAxis,extent]
  exact mul_le_mul (mul_le_mul (major_anti (by omega) (by omega)) (major_anti (by omega)
    (by omega)) (major_nn _) (major_nn _)) (major_anti (by omega) (by omega))
    (major_nn _) (mul_nonneg (major_nn _) (major_nn _))

theorem decay_sum (L : ℕ+) : (∑ k : Grid L, decay k) ≤ (2 * series)^3 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Fin L.val, ∑ j : Fin L.val, ∑ k : Fin L.val,
        oneAxis (L:=L) i * oneAxis (L:=L) j * oneAxis (L:=L) k :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => decay_le (L:=L) i j k
    _ = (∑ i : Fin L.val, oneAxis (L:=L) i)^3 := by
      rw [pow_succ,pow_two]
      simp only [← mul_sum,← sum_mul]
    _ ≤ _ := by
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => major_nn _) (oneAxis_sum L) _

#print axioms oneAxis_sum
#print axioms decay_sum
end YMCS.Curvature.Block.Wilson.Differences
end
