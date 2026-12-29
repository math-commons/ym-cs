import ClassicalAlphabet

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)
variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)}
    (b : Controls m H W) (a : Reach (anchor l M) W.op 26) (c : Small s.η U)
variable {V : Field M} {η z : ℝ} (g : ChartSize s.ρ η) (e : Small η V)
  (p : 0 ≤ z) (k : z ≤ s.limit)

def onFaces (s : Scale l m H) := Real.exp (s.r * (2*1)) * (64*s.ρ)^2

def onMismatch (s : Scale l m H) :=
  Real.exp (s.r * (2*(13*l.val))) * (1100*l.val*s.ρ)^2

lemma radius_small : s.ρ ≤ 1/128 := by
  have h : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have t := le_mul_of_one_le_left s.disk.hp h
  exact (t.trans s.outer).trans (by norm_num)

include b a c g e p k

theorem actual_faces :
    ∃ L : Site (fine l M) → Axis → HighSeries l M,
      (∀ x i, BoundAt s x (L x i) (onFaces s)) ∧
      ∀ (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) x i,
        evaluate (unitPoint u h) (L x i) =
          ↑(defect (face (shifted W U (s.σ*z) u) x (i+1) (i+2))) := by
  have f := fit_both W s b a c g e p k
  have d (x : Site (fine l M)) (i : Axis) := local_row (markAt l M) s.disk.data.pos.le
    (by norm_num : (0:ℝ) ≤ 1)
    (plaquette_bound (innerSite l M) s.disk.hp (radius_small s) x (i+1) (i+2))
    (YMCS.MeanSeries.face_local locate WilsonFree.step_len (sourceSite l M) (innerSite l M)
      (by intros; rfl) s.ρ x (i+1) (i+2)) f
  refine ⟨_,fun x i => (d x i).1,?_⟩
  intro u h x i
  obtain ⟨ha,hb,hc,_⟩ := values_read W s b a c g e p k u h
  rw [(d x i).2.1 _ _ ha hb,faceAt,hc]

theorem actual_mismatch :
    ∃ L : Site M → Axis → HighSeries l M,
      (∀ x i, BoundAt s (start l x) (L x i) (onMismatch s)) ∧
      ∀ (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) x i,
        evaluate (unitPoint u h) (L x i) =
          ↑(defect (lag l M (shifted W U (s.σ*z) u) V (x,i))) := by
  obtain ⟨D,bD⟩ := loss_local l M (scaledSite l) unit_step
    (fun i => resize (1/(l.val:ℝ)) (sourceSite l M i))
    (innerSite l M) (outerSite l M) (by intros; rfl) (by intros; rfl) s.disk.hp s.outer
  have hl (x : Site M) (i : Axis) : YMCS.AbsoluteComposition.Local (D (x,i))
      (sourceSite l M) (locate (start l x)) (13*l.val)
      (lossAt l M (innerSite l M) (outerSite l M) s.ρ (x,i)) := by
    refine ⟨(bD (x,i)).2.1,?_⟩
    intro u v t
    apply (bD (x,i)).2.2
    intro j hj
    rw [scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div,inv_mul_le_iff₀ (by positivity)] at hj
    apply t
    exact hj.trans_eq (mul_comm _ _)
  have d (x : Site M) (i : Axis) := local_row (markAt l M) s.disk.data.pos.le
    (by positivity : (0:ℝ) ≤ 13*l.val) (bD (x,i)).1 (hl x i) (fit_both W s b a c g e p k)
  refine ⟨_,fun x i => (d x i).1,?_⟩
  intro u h x i
  obtain ⟨ha,hb,hc,hd⟩ := values_read W s b a c g e p k u h
  rw [(d x i).2.1 _ _ ha hb,lossAt,hc,hd]


end
end YMCS.Torus.Vacuum.Slice
