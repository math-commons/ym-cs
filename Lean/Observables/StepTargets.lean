import StepSum

/-!
# The three terminal readings and the prices of intermediate changes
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


def faceDelta (i j : Axis) (a b : Color) (x : Site M) (u : Axis) (U : Field M) :=
  (Torus.face U (x + Prediction.d _ u) i j).val a b - (Torus.face U x i j).val a b

structure Targets (p : Setup l τ k) (B : Moves l N) (C : ℝ) (d : ℕ) : Prop where
  nonneg : 0 ≤ C
  edges : ∀ n ≤ d, ∀ a x i,
    rowTest p B 1 False C n x (angleEntry (selectAngles p) a x i)
  faces : ∀ n ≤ d, ∀ a x i j,
    rowTest p B 2 True C n x (faceRead p x i j a)
  shift : ∀ i j a b x u,
    rowTest p B 3 True C d x (faceDelta i j a b x u)

variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}

lemma Piece.larger (v : Piece p R₀ V₀ W₀ C vac G) (h : C ≤ D) :
    Piece p R₀ V₀ W₀ D vac G := by
  obtain ⟨f,⟨x,F,a,c,t,u,r⟩,b⟩ := v
  exact ⟨f,⟨x,F,a,c,t,u.trans h,r⟩,b⟩

lemma ChartSum.adjust {Y Z : ℕ → (Field N → ℂ) → Prop} {G' : Field N → ℂ}
    (v : ChartSum p W₀ C n Y G) (h : ∀ i f, Y i f → Z i f)
    (e : ∀ U, InPatch p U → G U = G' U) : ChartSum p W₀ C n Z G' := by
  obtain ⟨f,F,u,a,b,c,t⟩ := v
  exact ⟨f,F,u,a,b,fun i j => h i _ (c i j),fun U j => (e U j).symm.trans (t U j)⟩

def shapeFee (p : Setup l τ k) (C : ℝ) := max (stepBound p C 2) (stepBound p C 3)

theorem Targets.loops (w : Targets p B C d) (v : Steps p V B q d) (s : SingleChart p.t) :
    ∃ X : Atlas l N, LoopTests p (atlasStage l N X) V (stepCost p C)
      (stepBound p C 1) (fee p q) (shapeFee p C) d := by
  obtain ⟨X,b⟩ := v.read
  refine ⟨X,⟨b,Or.inr ⟨fee_nonnegative p v.small,v.strict,v.room X⟩,?_,?_⟩,?_⟩
  · intro n h a x i
    apply ((w.edges n h a x i).sum v h b).adjust
    · intro j f y
      exact y.larger (by rw [pow_one])
    intro U e
    simp only [pow_one,angleEntry,view,select_on s _ ((b n h).box U e)]
    rfl
  · intro i j a c x u
    apply ((w.shift i j a c x u).sum v le_rfl b).adjust
    · intro m f y
      apply y.larger
      rw [mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_right (le_max_right ..)
        (pow_nonneg (zero_le_one.trans (atlasStage l N X m).big) 3)
    exact fun _ _ => rfl
  intro n h a x i j
  apply ((w.faces n h a x i j).sum v h b).adjust
  · intro m f y
    exact y.larger (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  exact fun _ _ => rfl

#print axioms Piece.larger
#print axioms ChartSum.adjust
#print axioms Targets.loops

end YMCS.Marked.XJ.Match.Compatible.LocalLift
