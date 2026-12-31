import ParityTailSection
import ParityTailHistory
/-!
# Flat changes of a terminal representative lift to flat changes on the original grid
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


theorem curl_zero {x : Fields M} (a : curvatureEnergy x = 0) (f : Face M) :
    diff (links x) f = 0 := by
  obtain ⟨⟨⟨y,i⟩,c⟩,j⟩ := f
  have q : ∀ i, 0 ≤ Schur.faces (angle x i) := fun _ => div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by norm_num)
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => q i)).mp a c (mem_univ _)
  unfold Schur.faces at h
  rw [div_eq_zero_iff] at h
  have h := h.resolve_right (by norm_num)
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),mem_univ,forall_true_left,
    Complex.normSq_eq_zero] at h
  have b := h i j y
  rw [TreeQuotient.curl,YMCS.Curvature.Block.angle] at b
  exact Complex.ofReal_eq_zero.mp (by
    rw [diff,Ward.Path.curl,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_add]
    exact b)

theorem low_flat (v : Passage r X z ρ) (ht : 0 < τ) {A : v.last.Tangent}
    (a : curvatureEnergy A = 0) : curvatureEnergy (lowLift v.w.D A) = 0 := by
  obtain ⟨_,old⟩ := v.w.edge.solved
  exact low_null v.w.D old ht a

lemma pull_flat (e : F = G) {A : G.Tangent} (a : curvatureEnergy A = 0) :
    curvatureEnergy (Frame.pullTangent e A) = 0 := by subst G; exact a

lemma curl_sub (A B : Fields M) (f : Face M) :
    diff (links (A-B)) f = diff (links A) f - diff (links B) f := by
  simp only [diff,Ward.Path.curl,links,asSpace,Pi.sub_apply]
  ring

end Transport
open Transport
namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ)
include ht

theorem lifted_flat (i j : Fin (h.n+1)) {A : (t.edge j).first.Tangent}
    {x : t.LiftedFields} (w : t.Lifts j A x) (a : curvatureEnergy A = 0)
    (k : ℕ) (len : i.val+k = j.val) : curvatureEnergy (x i) = 0 := by
  induction k generalizing i with
  | zero =>
    have s : i = j := Fin.ext len
    rwa [s,w.1]
  | succ k ih =>
    let u : Fin (h.n+1) := ⟨i.val+1,by omega⟩
    have d : i < j := Fin.lt_def.mpr (by omega)
    rw [w.2 i d,t.exit_eq i u rfl]
    exact low_flat _ ht (pull_flat _ (ih u (by dsimp [u]; omega)))

theorem terminal_flat {A : (t.edge (Fin.last h.n)).last.Tangent}
    (a : curvatureEnergy A = 0) : curvatureEnergy (t.fromLast A) = 0 := by
  let j := Fin.last h.n
  obtain ⟨x,b⟩ := t.lifts j (lowLift (t.edge j).w.D A)
  rw [fromLast,t.back_eq _ j _ _ _ b]
  exact t.lifted_flat ht 0 j b (low_flat _ ht a) h.n (Nat.zero_add _)

theorem terminal_curl (A : (t.edge (Fin.last h.n)).last.Tangent) (f : Face (t.edge 0).first.grid) :
    Assembly.Smoothing.MatrixData.diff (Transport.links (t.fromLast (representative A))) f =
    Assembly.Smoothing.MatrixData.diff (Transport.links (t.fromLast A)) f := by
  have u := curl_zero (t.terminal_flat ht (representative_null A)) f
  unfold fromLast at *
  erw [map_sub,map_sub,curl_sub,sub_eq_zero] at u
  exact u

#print axioms terminal_curl
#print axioms Transport.curl_zero
#print axioms terminal_flat
end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
