import LevelPairedCommon
import FrameHistory
/-!
# Gauge-saturated angular balls and exact trimming
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}

def tube (M : Shape) (h : ℝ) : Set (Field M) :=
  {V | ∃ (g : Frames M) (v : Space M), ‖v‖ ≤ h ∧ lift v = rotate g V}

lemma tube_gauge (g : Frames M) (V : Field M) :
    rotate g V ∈ tube M h ↔ V ∈ tube M h := by
  constructor
  · rintro ⟨f,v,i,j⟩
    exact ⟨f*g,v,i,j.trans (rotate_both _ _ _)⟩
  rintro ⟨f,v,i,j⟩
  exact ⟨f*g⁻¹,v,i,by simpa only [rotate_both,inv_mul_cancel_right] using j⟩

lemma tube_small (k : ‖coord V‖ ≤ h) (e : lift (coord V) = V) : V ∈ tube M h :=
  ⟨1,_,k,e.trans (neutral _).symm⟩

lemma tube_mono (m : b ≤ h) : tube M b ⊆ tube M h := by
  rintro V ⟨g,v,k,e⟩
  exact ⟨g,v,k.trans m,e⟩

theorem tube_compact (M : Shape) (h : ℝ) : IsCompact (tube M h) := by
  have e : tube M h = Function.uncurry rotate ''
      ((Set.univ : Set (Frames M)) ×ˢ (lift '' Metric.closedBall 0 h)) := by
    ext V
    constructor
    · rintro ⟨g,v,i,j⟩
      refine ⟨(g⁻¹,lift v),⟨Set.mem_univ _,v,by simpa using i,rfl⟩,?_⟩
      change rotate g⁻¹ (lift v) = V
      rw [j,rotate_both,inv_mul_cancel,neutral]
    rintro ⟨⟨g,_⟩,⟨_,v,i,rfl⟩,rfl⟩
    exact (tube_gauge g _).mpr ⟨1,v,by simpa using i,(neutral _).symm⟩
  rw [e]
  apply (isCompact_univ.prod ((isCompact_closedBall _ _).image cont_lift)).image
  unfold Function.uncurry rotate
  fun_prop

def trimTube (W : Comparison.Window l M) (h : ℝ) : Comparison.Window l M where
  region := W.region ∩ Prod.snd ⁻¹' tube M h
  borel := W.borel.inter ((tube_compact _ _).measurableSet.preimage measurable_snd)
  frames g _ V y := and_congr (W.frames g _ _ y) (tube_gauge g V)

theorem trim_same (i : Identifies W Z t r) (z : V ∈ tube M h) :
    Identifies (trimTube W h) Z t r := by
  have e : (trimTube W h).fiber V = W.fiber V :=
    Set.ext fun _ => ⟨fun j => j.1,fun j => ⟨j,z⟩⟩
  exact ⟨i.tree,i.small,e.trans i.same⟩

#print axioms tube_compact
#print axioms trim_same

end YMCS.Level.PureGuard
