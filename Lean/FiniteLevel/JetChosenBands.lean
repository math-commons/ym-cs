import JetChosenRows
/-!
# Identification for prescribed rows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s}

namespace Resolution
variable (v : Resolution a)

theorem prefixes :
    Bands 4 v.pairPrefix v.direct ∧ Bands 2 v.meanPrefix v.passed := by
  obtain ⟨b₁,b₂,b₃,b₄⟩ := BoundMarks.pair_bands s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.D s.q v.G v.spare v.anchor v.ok.toTuning v.pair.1 v.stationary
  obtain ⟨y₁,y₂,y₃,y₄⟩ := BoundMarks.mean_bands s.p.s₂ v.P (TwoFields.corners s.l s.M)
    v.G v.H a.q v.spare v.anchor v.ok.toTuning v.carry.1
  dsimp only at b₁ b₂ b₃ y₁ y₂ y₃
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [pairPrefix,b₁,mul_zero]
  · rw [pairPrefix,b₂]
    rfl
  · rw [pairPrefix,b₃,mul_add]
    rfl
  · intro n hn
    exact (congrArg ((s.weight:ℂ) * ·) (b₄ n hn)).trans (mul_zero _)
  · rw [meanPrefix,y₁,mul_zero]
  · rw [meanPrefix,y₂]
    rfl
  · rw [meanPrefix,y₃,mul_add]
    rfl
  · intro n hn
    exact (congrArg ((a.w 0:ℂ) * ·) (y₄ n hn)).trans (mul_zero _)


theorem identify_prefixes :
    v.meanPrefix 2 + v.pairPrefix 4 = 0 ∧
    v.meanPrefix 4 + v.pairPrefix 6 = v.gaussianTerm ∧
    v.meanPrefix 6 + v.pairPrefix 8 = v.gaussianTerm + v.interactionTerm := by
  obtain ⟨b,g⟩ := v.prefixes
  rw [← v.identify.1,← v.identify.2,principal,correction]
  have h : v.meanPrefix 6 = v.passed 2 + v.passed 4 := g.2.2.1
  have d : v.pairPrefix 8 = v.direct 4 + v.direct 6 := b.2.2.1
  refine ⟨by rw [g.1,b.1,add_zero],congrArg₂ (· + ·) g.2.1 b.2.1,?_⟩
  rw [h,d,add_add_add_comm]
#print axioms identify_prefixes
end Resolution

theorem Common.resolve {L R : ℕ → ℂ} (h : a.Common L R) :
    ∃ v : Resolution a,
      Bands 4 L v.direct ∧ Bands 2 R v.passed := by
  obtain ⟨D,P,C,G,ok,r,temp,width,cost,density,low,H,g,base⟩ := h
  let v : Resolution a := ⟨D,H,P,C,G,ok,r,g,temp,width,cost,density⟩
  have l : L = v.pairPrefix := funext low
  have z : R = v.meanPrefix := funext base
  rw [l,z]
  exact ⟨v,v.prefixes⟩

#print axioms Common.resolve
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
