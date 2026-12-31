import ParityMixedHigh
/-!
# The mixed discrepancies vanish on all tangents of the initial frame
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet

def mixedAt := mixedGap (D:=(t.edge i).first) (A.gaussState t ht q i) (A.markScale t) k
def mixedTerm := (t.edge i).fresh (t.pairCores q i) ht
  (A.gaussState t ht q i) (A.markScale t) k

theorem initial_insertion :
    ∀ U V, (((t.edge 0).first.insertion k) U).im =
      (((t.edge 0).first.insertion k) V).im := by
  have a : (t.edge 0).first = t.frame 0 := t.before 0
  rw [a]
  cases k with
  | some i =>
    simp only [Frame.insertion,t.start.2 i]
    exact initial_real _ _ _ _ _ _
  | none =>
    have e : (t.frame 0).state.ψ = fun _ => 0 := A.empty t
    simp [Frame.insertion,e]

theorem mixed_start (B : (t.edge 0).first.Tangent) : A.mixedAt t ht q 0 k B = 0 := by
  let f := (t.edge 0).first.insertion k
  have d := Frame.read_insertion (D:=(t.edge 0).first) k (has_gate (t.system 0).move).pos
    (t.edge 0).w.start (Clover.path_tangent B)
  have b : (jet f B).im = 0 := by
    apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp d)
    apply tendsto_const_nhds.congr
    intro u
    have h := Probe.same_second (x:=fun _ => f 1)
      (y:=fun x => f (Wilson.path B x)) u (fun x => A.initial_insertion t k 1 (Wilson.path B x))
    exact (by simp [Probe.second,two_mul] : (0:ℝ) = (Probe.second (fun _ => f 1) u).im).trans h
  obtain ⟨x,h⟩ := A.start_state t ht q
  have e : ∀ U, (A.gaussState t ht q 0).mixedField k U = 0 := by
    rw [h]
    cases k with
    | none => exact fun _ => rfl
    | some i => fin_cases i <;> exact fun _ => rfl
  rw [mixedAt,mixedGap,e,e,sub_self,mul_zero,sub_zero]
  exact b

#print axioms initial_insertion
#print axioms mixed_start
end Aligned
end YMCS.Torus.ParityClover.Grid
end
