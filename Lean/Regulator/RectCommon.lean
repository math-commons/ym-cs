import RectCover
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
namespace Rect

def common (M N : Shape) : Shape := fun i =>
  ⟨Nat.lcm (M i).val (N i).val, Nat.lcm_pos (M i).pos (N i).pos⟩

lemma first (M N : Shape) : Rect M (common M N) := fun _ => Nat.dvd_lcm_left _ _
lemma second (M N : Shape) : Rect N (common M N) := fun _ => Nat.dvd_lcm_right _ _

lemma trans (a : Rect M N) (b : Rect N N') : Rect M N' := fun i => dvd_trans (a i) (b i)

lemma smallest (a : Rect M N') (b : Rect N N') : Rect (common M N) N' :=
  fun i => Nat.lcm_dvd (a i) (b i)

lemma common_fine (l : ℕ+) (M N : Shape) :
    common (fine l M) (fine l N) = fine l (common M N) := by
  funext i
  apply PNat.eq
  exact Nat.lcm_mul_left l.val (M i).val (N i).val

lemma count_map (M : Shape) : count M = ∏ i, ((M i).val:ℝ) := by
  simp [count,Site]

lemma count_mono (a : ∀ i, (M i).val ≤ (N i).val) : count M ≤ count N := by
  rw [count_map,count_map]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => by exact_mod_cast a i

lemma count_common (M N : Shape) : count (common M N) ≤ count M * count N := by
  rw [count_map,count_map,count_map,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
  exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos (M i).pos (N i).pos)
    (Nat.lcm_dvd (dvd_mul_right (M i).val (N i).val)
      (dvd_mul_left (N i).val (M i).val)))

lemma first_degree (M N : Shape) : ((first M N).degree:ℝ) ≤ count N := by
  apply le_of_mul_le_mul_left _ (count_pos M)
  rw [← (first M N).size]
  exact count_common _ _

lemma second_degree (M N : Shape) : ((second M N).degree:ℝ) ≤ count M := by
  apply le_of_mul_le_mul_left _ (count_pos N)
  rw [← (second M N).size,mul_comm]
  exact count_common _ _

lemma finer_degree (a : Rect M N) (l : ℕ+) : (a.finer l).degree = a.degree := by
  suffices h : ((a.finer l).degree:ℝ) = a.degree by exact_mod_cast h
  apply mul_left_cancel₀ (count_pos (fine l M)).ne'
  rw [← (a.finer l).size,count_dilation,count_dilation,a.size,mul_assoc]

end Rect

end Repeated

end
end YMCS.Torus.Vacuum.Forest
