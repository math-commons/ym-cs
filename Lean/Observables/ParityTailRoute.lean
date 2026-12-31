import ParityTailLinear
import LoopMarkedCoverGrid
/-!
# The product of the actual Schur maps and the metric of its parent sites
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}

def Reaches (l : ℕ+) (τ : ℝ) (n : ℕ) (T : Fields M → Fields N) : Prop :=
  ∃ (o : Site N → Site M) (a : Row M →ₗ[ℝ] Row N), Pure.Follows l τ n o a ∧
    (∀ B, links (T B) = a (links B)) ∧
    ∀ x y, (siteGap x y + 12) / (l.val:ℝ)^n ≤ siteGap (o x) (o y) + 12

lemma first : Reaches l τ 0 (@id (Fields M)) :=
  ⟨id,LinearMap.id,Pure.begin_at _ _ _,fun _ => rfl,fun _ _ => by simp⟩

lemma Reaches.move {T : Fields M → G.Tangent} (u : Reaches l τ n T) (d : F = G) :
    Reaches l τ n (fun B => Frame.pullTangent d (T B)) := by
  subst G
  exact u

theorem Reaches.advance (v : Passage r X z ρ) {T : Fields M → v.last.Tangent}
    (u : Reaches l τ n T) :
    Reaches l τ (n+1) (fun B => lowLift v.w.D (T B)) := by
  obtain ⟨o,a,q,t,d⟩ := u
  obtain ⟨i,C,h⟩ := v.w.edge.origin
  refine ⟨_,_,q.step h v.w.D,fun B => ?_,fun x y => ?_⟩
  · exact (low_rows v.w.D _).trans (congrArg (Pure.tangent v.w.D) (t B))
  · have b := (abs_le.mp (parent_gap (l:=l) (M:=v.w.M) x y)).1
    have k : 2 ≤ (l.val:ℝ) := by exact_mod_cast r.block
    rw [pow_succ',← div_div]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (d (parent l v.w.M x) (parent l v.w.M y))
    rw [add_div]
    have a₀ : 12 / (l.val:ℝ) ≤ 6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (show ∀ A B C : ℝ, -6 ≤ A - B → C ≤ 6 → B+C ≤ A+12 from
      fun _ _ _ d e => by linarith only [d,e]) _ _ _ b a₀

#print axioms first
#print axioms Reaches.move
#print axioms Reaches.advance
end Transport
end YMCS.Marked.XJ.Match.Compatible.Carry
end
