import ParitySourceSector
import JetQuarticBulk
/-!
# The imaginary part of every positive grade comes from the regular source

These are pointwise identities before Gaussian integration. The result
holds for any number of marks, with no reality assumption on their rows.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Degrees YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.RootCount YMCS.Vertices Comparison
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {m H ξ t z : ℝ} {s : Scale l m H}
    {x : Slot l M → ℝ} {k j : ℤ} {G : JointSource l M}

open BoundMarks YMCS.Curvature.Jet.Response YMCS.Marked.Rows
open YMCS.TagMoment
variable {n : ℕ} {P : Parameters}
  (D : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M)))
  (q : Fin n → Site (fine l M)) (b : Spare P)
  (X : Free l M ⊕ Fin n → Colour.Triple)
  (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G) (ok : Tuning s ξ P)
  (h : Common B t z k j G)

include a ok in
private lemma read_unmarked (Q : ℕ → ℕ → Prop) :
    let c := TwoFields.corners l M
    let V := alphabet s c D q G
    (∑' i, if Q (V.p i) (V.d i) then
      item V (YMCS.Marked.Rows.twice P b) tag (originFactors s c q) none X i else 0) =
      val (jetSector Q G) P.t (atSource s P (highClip P X)) := by
  let c := TwoFields.corners l M
  let V := TwoFields.input s c G
  have hx : ∀ i, ‖highClip P X i‖ ≤ P.δ/P.t := fun i => by simpa using highClip_mem P X i
  have e (i) : Input.clip P (highClip P X i) = highClip P X i := if_pos (hx i)
  dsimp only
  rw [← jetSector_read Q a ok _ hx]
  rw [← (show Function.Injective (Sum.inl : TwoFields.Letter l M (AngleSlot M) →
      Letters l M (AngleSlot M) n) from Sum.inl_injective).tsum_eq]
  · refine tsum_congr fun i => ?_
    have f : V.term P (highClip P X) i = V.term P (fun t => X (.inl t)) i := by
      simp only [Input.term,e]
      rfl
    change (if Q (V.p i) (V.d i) then
      vacuumFactor s c i * V.term P (fun t => X (.inl t)) i else 0) =
      if Q (V.p i) (V.d i) then vacuumFactor s c i * V.term P (highClip P X) i else 0
    rw [f]
  rintro (i|w) ne
  · exact ⟨i,rfl⟩
  refine (ne ?_).elim
  simp [item,tag,idTag]

include a ok h

theorem Common.grade_im (d : ℕ) :
    let c := TwoFields.corners l M
    (U (alphabet s c D q G) P tag (originFactors s c q) b (d+1) X).im =
      (evaluate (unitPoint _ (atSource_small s P (highClip P X)
        (fun i => by simpa using highClip_mem P X i) ok))
        (degreePart (d+1) (regular (cut G)))).im := by
  let Q := fun u _ : ℕ => u = d+1
  let x := atSource s P (highClip P X)
  have hx : Propagation.Box x :=
    atSource_small s P _ (fun i => by simpa using highClip_mem P X i) ok
  have e : (fun u => Q (u-2) u) = (fun u => u = d+1+2) := by
    funext u
    apply propext
    unfold Q
    omega
  have y := read_unmarked D q b X a ok Q
  dsimp only at y ⊢
  rw [jetSector_value _ _ hx,e] at y
  have f : U (alphabet s (TwoFields.corners l M) D q G) P tag
      (originFactors s (TwoFields.corners l M) q) b (d+1) X =
      (↑(P.t^2):ℂ)⁻¹ * evaluate (unitPoint x hx) (degreePart (d+1+2) (polePart (cut G))) +
      evaluate (unitPoint x hx) (degreePart (d+1) (regular (cut G))) := by
    refine Eq.trans ?_ y
    unfold U part
    apply tsum_congr
    intro i
    simp [Q]
  rw [f,Complex.add_im,Complex.mul_im,← Complex.ofReal_inv,Complex.ofReal_im,
    h.pole_real a hx (d+1+2),zero_mul,mul_zero,add_zero,zero_add]

theorem Common.drift_zero :
    let c := TwoFields.corners l M
    YMCS.Curvature.Jet.Response.drift (alphabet s c D q G) P tag (originFactors s c q) b X = 0 := by
  have v : degreePart 1 (regular (cut G)) = 0 := by
    apply Degrees.same
    intro i
    rw [degreePart,select_entry,at_zero_entry]
    split
    next hi => exact starts_iff.mpr (h.no_linear a) i (by omega)
    rfl
  dsimp only [YMCS.Curvature.Jet.Response.drift]
  rw [h.grade_im D q b X a ok 0,v]
  simp

theorem Common.fourth_zero :
    let c := TwoFields.corners l M
    (fourth (alphabet s c D q G) P tag (originFactors s c q) b X).im = 0 := by
  let Q := fun u v : ℕ => u = 2 ∧ v = 4
  let x := atSource s P (highClip P X)
  have hx : Propagation.Box x :=
    atSource_small s P _ (fun i => by simpa using highClip_mem P X i) ok
  have e : (fun u => Q (u-2) u) = (fun u => u = 4) := by
    funext u
    apply propext
    unfold Q
    omega
  have r : Degrees.select (fun u => Q u u) (regular (cut G)) = 0 := by
    apply Degrees.same
    intro i
    rw [select_entry,at_zero_entry,if_neg (by unfold Q; omega)]
  have y := read_unmarked D q b X a ok Q
  dsimp only at y ⊢
  rw [jetSector_value _ _ hx,e,r,map_zero,add_zero] at y
  have f : fourth (alphabet s (TwoFields.corners l M) D q G) P tag
      (originFactors s (TwoFields.corners l M) q) b X = (↑(P.t^2):ℂ)⁻¹ * evaluate (unitPoint x hx) (degreePart 4 (polePart (cut G))) := by
    refine Eq.trans ?_ y
    unfold fourth
    apply tsum_congr
    intro i
    simp [Q]
  rw [f,Complex.mul_im,← Complex.ofReal_inv,Complex.ofReal_im,
    h.pole_real a hx 4,zero_mul,mul_zero,add_zero]

#print axioms Common.grade_im
#print axioms Common.drift_zero
#print axioms Common.fourth_zero
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
