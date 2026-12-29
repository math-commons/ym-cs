import RankRate
/-! The first d weights approach one, and the full tail vanishes at an exponential rate. A three-moment proof gives explicit constants. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {S : Spectrum F} {W : ℕ → ℝ} {d : ℕ} {A B D μ : ℝ}

def Cluster (W : ℕ → ℝ) (d : ℕ) (ε : ℝ) :=
  (∀ i, i < d ↔ 1/3 ≤ W i) ∧ (∀ i < d, (W i - 1)^2 ≤ 12*ε) ∧
    (∑' i, W (i+d)) ≤ 16*ε

lemma Three.cluster (w : Three W A B D) (p : ∀ i, i < d ↔ 1/3 ≤ W i)
    (a : |A-d| ≤ ε) (b : |B-d| ≤ ε) (c : |D-d| ≤ ε) :
    Cluster W d ε := by
  have k (i : ℕ) : 0 ≤ W i*(W i-1)^2 := mul_nonneg (w.nn i) (sq_nonneg _)
  have v : D-2*B+A ≤ 4*ε := by
    rw [abs_le] at a b c
    linarith
  refine ⟨p,?_,?_⟩
  · intro i hi
    have h := (le_hasSum w.defect i (fun j _ => k j)).trans v
    linarith only [h,mul_le_mul_of_nonneg_right ((p i).mp hi) (sq_nonneg (W i-1))]
  have j (i : ℕ) : W (i+d) ≤ 4*(W (i+d)*(W (i+d)-1)^2) := by
    have e : W (i+d) < 1/3 := lt_of_not_ge fun h => by have := (p _).mpr h; omega
    have g : 1 ≤ 4*(W (i+d)-1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left g (w.nn (i+d))]
  have m := (summable_nat_add_iff d).mpr w.first.summable
  have q := (summable_nat_add_iff d).mpr w.defect.summable
  refine (m.tsum_le_tsum j (q.mul_left 4)).trans ?_
  rw [tsum_mul_left]
  have s := w.defect.summable.sum_add_tsum_nat_add d
  rw [w.defect.tsum_eq] at s
  linarith only [v,s,sum_nonneg (s := range d) (fun i _ => k i)]

theorem Fast.cluster (h : Fast F z d A μ) (hd : 0 < d) (l : Uniform F z (log d))
    (S : Spectrum F) (k : 1 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L),
      ∀ y ∈ Set.Icc L (K*L), Cluster (weights S z t x y) d (A*exp (-μ*L)) := by
  filter_upwards [eventually_gt_atTop 0,l.pin hd S k,h (3*K)] with L p q v
  intro t ht x hx y hy
  have i : Set.Icc L (K*L) ⊆ Set.Icc L (3*K*L) :=
    Set.Icc_subset_Icc le_rfl (by nlinarith)
  have a := three S z (p.trans_le ht.1) (p.trans_le hx.1) (p.trans_le hy.1)
  refine a.cluster (q _ ht _ hx _ hy).1 (v t (i ht) x (i hx) y (i hy)) ?_ ?_
  · exact v _ ⟨by linarith [ht.1],by linarith [ht.1,ht.2]⟩ _ (i hx) _ (i hy)
  exact v _ ⟨by linarith [ht.1],by linarith [ht.1,ht.2]⟩ _ (i hx) _ (i hy)

end LimitRank

end Exterior
end YMCS.Five
end
