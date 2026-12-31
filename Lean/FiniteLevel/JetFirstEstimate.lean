import ParityCarryTheorem
/-!
# Testing a centered connected insertion against the unrestricted normalized law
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
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

open YMCS.SpatialCost YMCS.MarkedIntegral

lemma silent (i : Fin 2) (hb : 0 < b) :
    Runs p a Y β X i (fun _ => 0) b := by
  constructor
  intro M T n _ _
  refine ⟨0,0,?_,fun u q h => ?_⟩
  · rw [zeroCost]
    positivity
  simp

theorem Back.single (v : Back r X z m Y β I) (hz : 0 < z) (h : r.threshold ≤ β)
    (run : Runs p r.a Y β X 0 f (r.leaf z β)) (good : Bounded f ∧ GaugeFixed f)
    (zero : f 1 = 0) (full : PricedField (2*r.leaf z β) f) :
    ‖I.normalizedProbe f‖ ≤ r.back m * units z β := by
  have u := units_pos hz (r.floor.trans_le (r.threshold_floor.trans h))
  have c := r.cap_pos
  have q : regularMarks ![f,fun _ => 0] := by
    intro i
    fin_cases i
    · exact good
    exact ⟨bounded_scalar _ _,fun _ _ => rfl⟩
  have d : ∃ d : State r X z Y β, d.φ 0 = f := by
    refine ⟨⟨![f,fun _ => 0],fun _ => 0,q,⟨bounded_scalar _ _,fun _ _ => rfl⟩,rfl,?_,
      silent _ (r.bond_pos hz h),?_,⟨measurable_const,fun _ => ?_⟩⟩,rfl⟩
    · intro i
      fin_cases i
      · exact run
      exact silent _ (r.leaf_pos hz h)
    · intro i
      fin_cases i
      · change PricedField _ (center f)
        have eq : center f = f := by funext x; simp [center,zero]
        rw [eq]
        exact full.relax (Rule.cap_leaf hz h)
      change PricedField _ (fun _ => (0:ℂ) - 0)
      exact ⟨measurable_const,fun _ => by simp; positivity⟩
    exact norm_zero.trans_le (mul_pos r.mixedCap_pos u).le
  obtain ⟨d,e⟩ := d
  simpa only [e,zero,sub_zero] using v d 0

#print axioms Back.single
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
