import StepSeries

/-!
# Summing the changes in the real chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}


def rowTest (p : Setup l τ k) (B : Moves l N) (m : ℕ) (vac : Prop)
    (C : ℝ) (n : ℕ) (x : Site (subGrid l N n)) (f : Field (subGrid l N n) → ℂ) :=
  ∃ z R, RowSequence p B m vac C n x z R ∧
    ∀ U, InPatch p U → R n U = ((l.val:ℝ)^n)^m • f U

def stepCost (p : Setup l τ k) (C : ℝ) := max 1 (fee p C)

lemma RowSequence.initial (w : RowSequence p B m vac C n u z R)
    (b : StageRead p (atlasStage l N X 0) (V 0)) :
    ∃ F, cost (rowCost p n N u) F ≤ stepCost p C ∧
      FieldSeries p.t p.c (R 0 ∘ view p (V 0)) F := by
  have e := w.localAt 0 (Nat.zero_le _)
  rw [pow_zero,one_pow,mul_one] at e
  obtain ⟨F,h,c⟩ := input_series b (e.fee_at X (w.parents (Nat.zero_le _)))
  exact ⟨F,h.trans (le_max_right ..),c⟩

lemma RowSequence.telescopes (_w : RowSequence p B m vac C n u z R)
    (v : Steps p V B q d) (h : n ≤ d) (U : Field N) (b : InPatch p U) :
    R n (view p (V n) U) = R 0 (view p (V 0) U) +
      ∑ i ∈ range n, increment p B R i (view p (V i) U) := by
  let Y := fun i => R i (view p (V i) U)
  have g (i) (s : i ∈ range n) :
      increment p B R i (view p (V i) U) = Y (i+1) - Y i := by
    simp only [increment,Y,view,v.traj i ((mem_range.mp s).trans_le h) U b]
  rw [sum_congr rfl g,sum_range_sub,add_sub_cancel]

theorem rowTest.sum {f : Field (subGrid l N n) → ℂ}
    (t : rowTest p B m vac C n u f)
    (v : Steps p V B q d) (h : n ≤ d)
    (b : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i)) :
    ChartSum p (rowCost p n N u) (stepCost p C) n
      (fun i => Piece p (atlasStage l N X i) (V i) (rowCost p n N u)
        (stepBound p C m * ((atlasStage l N X i).b)^m) vac)
      (fun U => ((atlasStage l N X n).b)^m • f (view p (V n) U)) := by
  obtain ⟨z,R,w,t⟩ := t
  obtain ⟨F,a,c⟩ := w.initial (b _ (Nat.zero_le _))
  refine ⟨_,F,fun i => increment p B R i ∘ view p (V i),a,c,?_,?_⟩
  · intro i s
    obtain ⟨x,y⟩ := w.vanish v h s
    exact ⟨_,w.charge v h X s,x,w.slopes i s,y,fun _ _ => rfl⟩
  intro U e
  rw [atlas_scale]
  exact (t (view p (V n) U) ⟨_,(b n h).box U e,rfl⟩).symm.trans (w.telescopes v h U e)

#print axioms RowSequence.initial
#print axioms RowSequence.telescopes
#print axioms rowTest.sum

end YMCS.Marked.XJ.Match.Compatible.LocalLift
