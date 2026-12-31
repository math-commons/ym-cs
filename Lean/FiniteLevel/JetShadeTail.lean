import JetShadePrefix
import JetShadeParts
import JetChosenBands
/-!
# The imaginary part of a covariance with real input marks
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.SpatialCost Torus.WilsonFree

lemma odd_series {x : Site M} {X : AbsoluteComposition.Series (AngleSlot M)}
    (h : cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) X ≤ b)
    (e : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ∀ t : ∀ i, |u i| ≤ 1,
      (evaluate (MeanSeries.unitPoint u t) X).im = (f (expPoint p.t u)).im) :
    Rated p x (oddPart f) b := by
  refine ⟨0,(1/2:ℝ) • (X+(-1:ℝ) • reflected X),?_,fun u y t => ?_⟩
  · rw [scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine (mul_le_mul_of_nonneg_left (addCost _ _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [scaleCost,abs_neg,abs_one,one_mul,reflect_cost]
    linarith
  change Evaluation.test _ _ = _
  rw [map_smul,map_add,map_smul]
  change (1/2:ℝ) • (evaluate _ X + (-1:ℝ) • evaluate _ (reflected X)) = _
  rw [reflect_eval _ (unit_real u t),Complex.star_def]
  simp only [oddPart,sub_zero,← e u y t,Complex.real_smul]
  apply Complex.ext <;> simp
  ring

end Carry
namespace PairStep.Inherited
open Carry YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} (a : Inherited s)

lemma has_rows : Nonempty (Resolution a) := by
  obtain ⟨_,h,_⟩ := s.expansion
  obtain ⟨_,q,_⟩ := a.expansion h
  obtain ⟨v,_⟩ := q.resolve
  exact ⟨v⟩

namespace Resolution
variable {a} (v : Resolution a)

include v in
set_option maxHeartbeats 1400000 in
theorem imaginary_tail (r : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    Rated s.p s.home (oddPart s.covariance)
      (s.weight * (exp (3*s.p.s₂.r) * (exp (-s.separation) *
        (YMCS.Curvature.Jet.coefficient 4 / s.p.ε * s.ε)^4))) := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have r₀ : 0 ≤ rateOut s.p.s₂ - s.p.s₂.r := by
    have e : (2:ℝ) ≤ s.l.val := by exact_mod_cast s.hl
    rw [rateOut]
    nlinarith [s.p.s₂.disk.data.pos]
  obtain ⟨X,t,y⟩ := BoundMarks.joint_tail s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.D s.q v.G 4 v.spare v.anchor v.ok.toTuning v.pair.1 s.p.s₂.disk.data.pos.le r₀ (by ring)
  rw [v.temp,v.width] at t
  refine odd_series (X:=s.weight • X) ?_ ?_
  · rw [SpatialCost.scaleCost,abs_of_pos s.wp']
    exact mul_le_mul_of_nonneg_left ((pair_home_bound s.p.s₂ _ _).trans
      (mul_le_mul_of_nonneg_left t (exp_pos _).le)) s.wp'.le
  intro u b z
  obtain ⟨T,_,field⟩ := v.pair.2 u b
  obtain ⟨org,scale⟩ := v.density u b T
  have e := read_pair s.cut s.pos b T v.temp v.width v.ok v.anchor v.pair.1 s.valid z org scale field
  rw [y (fun j => (u j:ℂ)) (fun j => by simpa using z j),← Complex.ofReal_mul,← weight] at e
  change (Evaluation.test _ (s.weight • X)).im = (pairAverage _ _ _ _ _).im
  rw [map_smul,e]
  change (s.weight • evaluate (MeanSeries.unitPoint u z) X).im =
    ((s.weight:ℂ) * (v.onBackground u + evaluate (MeanSeries.unitPoint u z) X)).im
  simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_im,Complex.add_im,
    v.real_prefix r b,zero_add,zero_mul]

#print axioms imaginary_tail
end Resolution
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
