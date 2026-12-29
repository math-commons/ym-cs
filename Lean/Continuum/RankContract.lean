import RankBackward
/-! An aspect-preserving contraction on rectangles. The multiplier 64 or 32 is chosen separately in each coordinate. -/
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

variable {S : Spectrum F} {d : ℕ} {I J U : Set ℝ}

def FitsInside (I J : Set ℝ) :=
  ∀ t ∈ I, ∃ m : ℕ, 32 ≤ m ∧ (m:ℝ)*t ∈ J ∧ 2*((m:ℝ)*t) ∈ J

lemma shift_inside (hR : 0 < R) (k : 4 ≤ K) :
    FitsInside (Set.Icc R (K*R)) (Set.Icc (64*R) (K*(64*R))) := by
  intro t ht
  have q := mul_le_mul_of_nonneg_right k hR.le
  rcases le_total t (2*R) with p|p
  · refine ⟨64,by decide,?_,?_⟩ <;> constructor <;> norm_num <;> linarith [ht.1]
  refine ⟨32,le_rfl,?_,?_⟩ <;> constructor <;> norm_num <;> linarith [ht.2]

lemma Good.one_axis (u : Good S z d δ U) (i : I ⊆ U) (j : J ⊆ U)
    (p : FitsInside I J) (a : t ∈ I) (b : x ∈ U) (c : y ∈ U)
    (e : ∀ s ∈ J, CloseAt F z d ε s x y) :
    CloseAt F z d (ε/2+2*δ) t x y := by
  obtain ⟨m,q,f,g⟩ := p t a
  exact u.pull (i a) b c q (j f) (j g) (e _ f) (e _ g)

lemma CloseAt.rotate (v : CloseAt F z d ε t x y) (a : Trace F)
    (p : 0 < t) (q : 0 < x) (u : 0 < y) : CloseAt F z d ε y t x := by
  rwa [CloseAt,Z,← excess_turn a p q u]

def Accuracy (F : Box) (z : ℝ) (d : ℕ) (ε : ℝ) (I : Set ℝ) :=
  ∀ t ∈ I, ∀ x ∈ I, ∀ y ∈ I, CloseAt F z d ε t x y

theorem Good.contract (u : Good S z d δ U) (i : I ⊆ U) (j : J ⊆ U) (p : FitsInside I J)
    (e : Accuracy F z d ε J) (a : 0 ≤ ε) (v : 0 ≤ δ) :
    Accuracy F z d (ε/2+4*δ) I := by
  intro t ht x hx y hy
  have b : CloseAt F z d (((ε/2+2*δ)/2+2*δ)/2+2*δ) t x y := by
    refine u.one_axis i j p ht (i hx) (i hy) (fun s hs => ?_)
    have g : CloseAt F z d ((ε/2+2*δ)/2+2*δ) x y s := by
      refine u.one_axis i j p hx (i hy) (j hs) (fun w hw => ?_)
      have f : CloseAt F z d (ε/2+2*δ) y s w :=
        u.one_axis i j p hy (j hs) (j hw) (fun l hl => e l hl s hs w hw)
      exact f.rotate S.tr (u.1 _ (i hy)) (u.1 _ (j hs)) (u.1 _ (j hw))
    exact g.rotate S.tr (u.1 _ (i hx)) (u.1 _ (i hy)) (u.1 _ (j hs))
  unfold CloseAt at b ⊢
  linarith only [a,b,v]

lemma Good.shift (hR : 0 < R) (k : 4 ≤ K) (u : Good S z d δ (Set.Icc R (64*K*R)))
    (e : Accuracy F z d ε (Set.Icc (64*R) (K*(64*R)))) (a : 0 ≤ ε) (v : 0 ≤ δ) :
    Accuracy F z d (ε/2+4*δ) (Set.Icc R (K*R)) := by
  refine u.contract (Set.Icc_subset_Icc le_rfl ?_) (Set.Icc_subset_Icc ?_ ?_)
    (shift_inside hR k) e a v
  · exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  · linarith
  exact le_of_eq (by ring)

end LimitRank

end Exterior
end YMCS.Five
end
