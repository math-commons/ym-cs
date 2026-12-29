import MarkedCriterion
import CellOrigin

/-! Exact translations of products, with signed determinant and all seam signs. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}

lemma same_expectation {M : Shape} {φ : Field N → Field M} {l : ℤ}
    (m : MeasurePreserving φ (prior N) (prior M))
    (d : ∀ U, density β l (φ U) = density β k U)
    (f : Field M → ℂ) (hf : Continuous f) :
    expectation β l f = expectation β k (fun U => f (φ U)) := by
  have z : Z M β l = Z N β k := by
    unfold Z
    rw [← m.map_eq,integral_map m.measurable.aemeasurable]
    · simp only [d]
    rw [m.map_eq]
    exact (density_continuous β l).aestronglyMeasurable
  unfold expectation
  rw [z,← m.map_eq,integral_map m.measurable.aemeasurable]
  · simp only [d]
  rw [m.map_eq]
  exact ((density_continuous β l).mul hf).aestronglyMeasurable

lemma face_slide (v : Site N) (U : Field N) (x : Site N) (i j : Axis) :
    face (slide v U) x i j = face U (addr v x) i j := by
  simp only [face,slide,addr_step]

lemma density_slide (v : Site N) (U : Field N) (β : ℝ) (k : ℤ) :
    density β k (slide v U) = density β k U := by
  have h : energy (slide v U) = energy U := by
    refine Fintype.sum_equiv (addr v) _ _ fun x => ?_
    simp only [face_slide]
  simp only [density,Torus.gauge,h,slide_det]

lemma addr_back (v x : Site N) (i : Axis) (s : Bool) :
    addr v (back x i s) = back (addr v x) i s := by
  cases s
  · rfl
  change x - Pi.single i 1 + v = x + v - Pi.single i 1
  abel

lemma path_slide (v : Site N) (U : Field N) (x : Site N) (i : Axis) (s : Bool) :
    path (slide v U) x i s = path U (addr v x) i s := by
  simp only [path,slide,addr_back]

lemma Y_slide (v : Site N) (U : Field N) (x : Site N) (p : Label) (β : ℝ) :
    Y β (slide v U) x p = Y β U (addr v x) p := by
  simp only [Y,clover,leaf,path_slide,face_slide,addr_back]

theorem target_const (β : ℝ) (k : ℤ) (p : Label) (x y : Site N) :
    target β k p x = target β k p y := by
  have e : addr (y-x) x = y := by change x+(y-x)=y; abel
  unfold target
  rw [same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _
    (Y_continuous β x p)]
  simp only [Y_slide,e]

theorem moment_shift (v : Site N) (a β : ℝ) (k : ℤ) (m : ℕ+)
    (p : Fin n → Label) (x : Fin n → Site N) :
    moment a β k m p x = moment a β k m p (fun i => x i + v) := by
  have h : Continuous (fun U => ∏ i, Q a β k m (p i) (x i) U) :=
    continuous_finsetProd _ fun i _ =>
      ((Y_continuous β (x i) (p i)).sub continuous_const).div_const _
  unfold moment
  rw [same_expectation (slide_law v) (fun U => density_slide _ U β k) _ h]
  simp only [Q,Y_slide]
  rfl

theorem diff_origin (k : ℤ) (p : Fin n → Label) (j : Fin n) (o : Observation 1 n) :
    diffRead k p o j = single o.grid.a (beta 1 o.grid.a) k o.grid.ref
      (p j) (0 : Site o.grid.sides) := by
  unfold diffRead single
  rw [target_const _ _ _ (o.node j) 0]

end YMCS.Marked
end
