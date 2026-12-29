import BellCurvature
/-!
# A maximum of variance times the squared distance to the ends
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def margin (β R x : ℝ) := min (x-β/2) (β*R+β-x)

def spend (k : ℤ) (D : ℝ) := 4*((spanFactor k D-1) * (2*jumpFactor k D))

lemma spend_pos (p : Prices 1 D) (k : ℤ) : 0 < spend k D := by
  have a := sub_pos.mpr (span_large p k)
  have b := zero_lt_one.trans (jump_large p k)
  unfold spend
  positivity

structure Summit (N : Shape) (k : ℤ) (β D x : ℝ) : Prop where
  even : EvenBox N
  fee : Prices 1 D
  base : 0 < β
  sits : x ∈ Set.Icc (β/2) (β*spanFactor k D+β)
  high : IsMaxOn (fun y => margin β (spanFactor k D) y ^ 2 * fluctuation N k y)
    (Set.Icc (β/2) (β*spanFactor k D+β)) x
  bulk : V N ≤ (margin β (spanFactor k D) x ^ 2 * fluctuation N k x) * spend k D

theorem summit (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 2 ≤ V N)
    (h : ready N (β*spanFactor k D)) : ∃ x, Summit N k β D x := by
  have b : 0 < β := by linarith only [u.2.1]
  obtain ⟨t,j,s⟩ := point u p k v h
  let R := spanFactor k D
  have y : t ∈ Set.Icc (β/2) (β*R+β) := ⟨by linarith [j.1],by linarith [show t < β*R from j.2]⟩
  have f : ContinuousOn (fun z => margin β R z ^ 2 * fluctuation N k z)
      (Set.Icc (β/2) (β*R+β)) := by
    refine ContinuousOn.mul ?_ (fun z a =>
      (curvature_cont N k ((half_pos b).trans_le a.1)).continuousWithinAt)
    unfold margin
    fun_prop
  obtain ⟨x,a,m⟩ := isCompact_Icc.exists_isMaxOn ⟨_,y⟩ f
  refine ⟨x,u.1,p,b,a,m,?_⟩
  have r : β/2 ≤ margin β R t := le_min (by linarith [j.1]) (by linarith [show t < β*R from j.2])
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos b).le r 2)
    (Facet.variance_nn u.1 k (b.trans j.1).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (z.trans (isMaxOn_iff.mp m t y)) (spend_pos p k).le)
  unfold spend
  exact s.trans_eq (by ring)

lemma Summit.positive (m : Summit N k β D x) :
    0 < margin β (spanFactor k D) x ∧ 0 < fluctuation N k x := by
  have h := pos_of_mul_pos_left ((Vpos N).trans_le m.bulk) (spend_pos m.fee k).le
  have f := pos_of_mul_pos_right h (sq_nonneg _)
  have j : 0 ≤ margin β (spanFactor k D) x :=
    le_min (sub_nonneg.mpr m.sits.1) (sub_nonneg.mpr m.sits.2)
  exact ⟨j.lt_of_ne (fun e => by rw [← e] at h;norm_num at h),f⟩

#print axioms spend_pos
#print axioms summit
#print axioms Summit.positive
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
