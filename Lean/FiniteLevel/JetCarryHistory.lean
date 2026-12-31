import JetCarryRoute
/-!
# Conversion to the full set of cluster history estimates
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
open Cluster PairStep PairStep.Inherited
variable {P : Controls} {z μ ν : ℝ} {n : ℕ} {s t u : Sample}
variable {r : Rule p} {X : Locations 2} {ρ : ℝ} {initial : Frame r X z → Prop}
  {d e : Frame r X z} {J : Law}

namespace Route

theorem history (v : Route ρ initial P (n+1) s t F μ d J) (hz : 0 < z) (ht : F ≤ P.F) (hm : μ ≤ P.M) :
    ∃ h : Cluster.History k P z s, h.n = n ∧ h.path (n+1) = t ∧
      (h.T (Fin.last h.n)).output = F ∧ Nonempty (Linked r X ρ initial h) := by
  choose e a b c g m j j₁ j₂ j₃ j₄ j₅ using fun i : Fin (n+1) => v.steps i i.isLt
  let x := fun j : ℕ => if j < n+1 then z*v.y (j+1) else 0
  have eq (i : Fin (n+1)) : x i = z*(e i).s.output := by
    rw [c i]
    exact if_pos i.isLt
  have nn (i : ℕ) : 0 ≤ x i := by
    by_cases h : i < n+1
    · rw [show x i = _ from eq ⟨i,h⟩]
      exact (mul_pos hz (output_pos _)).le
    exact (if_neg h : x i = 0).ge
  have y : YMCS.Curvature.Scales.Cascade (n+1) x := by
    refine ⟨fun i _ => nn i,fun i h => ?_⟩
    by_cases k : i+1 < n+1
    · rw [show x i = _ from if_pos h,show x (i+1) = _ from if_pos k,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (g ⟨i+1,k⟩) hz.le
    rw [show x (i+1) = 0 from if_neg k,mul_zero]
    exact nn i
  have f : (e (Fin.last n)).s.output = F := (c _).trans v.last
  refine ⟨⟨n,v.path,v.start,fun i => (e i).s,fun i => (e i).a,fun i => (e i).v,x,a,b,
    ⟨y,eq,?_,fun i => (e i).width,?_⟩,?_,?_,f.trans_le ht,(e _).last (f.trans_le ht),
      (m _ rfl).trans_le hm⟩,rfl,v.stop,f,⟨⟨v.frame,v.origin,j,j₁,j₂,j₃,v.restricted,v.bare,j₄,j₅,v.initialAction⟩⟩⟩
  · intro i
    rw [eq]
    exact (e i).gap
  · intro i j
    rw [eq]
    exact (e i).small j
  · intro i
    rw [eq]
    exact ⟨(e i).close,(e i).far⟩
  intro i
  rw [eq]
  exact ⟨(e i).rate,(e i).inner,(e i).outer⟩

#print axioms history
end Route
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
