import WOffsetLine
/-! The transverse coordinate may vary independently at each cutoff. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

namespace Projection
variable (J : Projection) {D : ∀ i, Plane.Base (M i) → ℂ} {F : UnitAddCircle → ℂ}

lemma splice_small {x : ℕ → Area} (w : Tendsto (fun i => J.normal (x i)) atTop (𝓝 0))
    (y : ℕ → Area) :
    Tendsto (fun i => J.splice 0 (y i) - J.splice (x i) (y i)) atTop (𝓝 0) := by
  cases J
  · have b : Tendsto (fun i => -(x i).1) atTop (𝓝 0) := by simpa only [neg_zero] using! w.neg
    simpa [splice,Prod.mk_sub_mk] using! b.prodMk_nhds
      (tendsto_const_nhds (x:=(0:UnitAddCircle)))
  have b : Tendsto (fun i => -(x i).2) atTop (𝓝 0) := by simpa only [neg_zero] using! w.neg
  simpa [splice,Prod.mk_sub_mk] using! (tendsto_const_nhds (x:=(0:UnitAddCircle))).prodMk_nhds b

lemma cont_small {x : ℕ → Area} (w : Tendsto (fun i => J.normal (x i)) atTop (𝓝 0))
    (y : ℕ → Area) {C : Area → ℂ} (c : Continuous C) :
    Tendsto (fun i => C (J.splice 0 (y i)) - C (J.splice (x i) (y i))) atTop (𝓝 0) := by
  have z := J.splice_small w y
  have h := CompactSpace.uniformContinuous_of_continuous c
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨δ,d,g⟩ := Metric.uniformContinuous_iff.mp h ε e
  filter_upwards [Metric.tendsto_nhds.mp z _ d] with i l
  rw [dist_zero_right,← dist_eq_norm]
  apply g
  rwa [dist_zero_right,← dist_eq_norm] at l

lemma axis_stable {X Y : ℕ → ℕ} (d : Setting M b₀ k X Y θ α γ)
    {t : Date} (h : Near (span M) atTop u t.val) {z : Area} (b : Gap α γ (J.normal z))
    (l : Tendsto (fun i => chart _ (v i)) atTop (𝓝 z))
    {x : ∀ i, Plane.Base (M i)} (e : Tendsto (fun i => J.normal (chart _ (x i))) atTop (𝓝 0))
    (y : ∀ i, Plane.Base (M i)) :
    Tendsto (fun i => ratio M b₀ k X Y u i (v i - J.splice 0 (y i)) -
      ratio M b₀ k X Y u i (v i - J.splice (x i) (y i))) atTop (𝓝 0) := by
  cases J
  · have c : Tendsto (fun i => ZMod.toAddCircle ((v i).1-(x i).1)) atTop (𝓝 z.1) := by
      simpa only [map_sub,sub_zero] using! l.fst_nhds.sub e
    have q := d.axis StripFrame.first b t.property h
      (from_chart d.cube 0 (fun i => (v i).1-(x i).1) d.b.1 b c)
      (from_chart d.cube 0 (fun i => (v i).1) d.b.1 b l.fst_nhds) (fun i => v i-y i)
    refine q.congr fun i => ?_
    have a : v i - first.splice 0 (y i) = ((v i).1,(v i-y i).2) :=
      Prod.ext (sub_zero _) rfl
    rw [first_slot,first_slot,a]
    rfl
  have c : Tendsto (fun i => ZMod.toAddCircle ((v i).2-(x i).2)) atTop (𝓝 z.2) := by
    simpa only [map_sub,sub_zero] using! l.snd_nhds.sub e
  have q := d.axis StripFrame.second b t.property h
    (from_chart d.cube 1 (fun i => (v i).2-(x i).2) d.b.1 b c)
    (from_chart d.cube 1 (fun i => (v i).2) d.b.1 b l.snd_nhds) (fun i => v i-y i)
  refine q.congr fun i => ?_
  have a : v i - second.splice 0 (y i) = ((v i-y i).1,(v i).2) :=
    Prod.ext rfl (sub_zero _)
  rw [second_slot,second_slot,a]
  rfl

end Projection
#print axioms Projection.axis_stable

end YMCS.Torus.WilsonLoop.Time.Separation
