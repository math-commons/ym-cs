import ParityWilsonMaxwell
/-!
# Point inversion of the finite Maxwell law on plaquettes

Inverting all links about p/2 preserves the Maxwell bilinear form.
The quotient argument tests the joint law of all curls, so a choice
of harmonic gauge is unnecessary.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus hiding face
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open Matching
variable {L : ℕ+}

def reflect (p : Point L) : Config L →L[ℝ] Config L :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A c x i => -A c (p-x-stepVec L i) i
    map_add' := by intro A B; funext c x i; simp [add_comm]
    map_smul' := by intro a A; funext c x i; simp }

lemma reflect_apply (p : Point L) (A : Config L) (c : Axis) (x : Point L) (i : Axis) :
    reflect p A c x i = -A c (p-x-stepVec L i) i := rfl

lemma reflect_twice (p : Point L) (A : Config L) : reflect p (reflect p A) = A := by
  funext c x i
  rw [reflect_apply,reflect_apply,neg_neg]
  congr 2
  abel

lemma face_reflect (p : Point L) (A : Config L) (c : Axis) (x : Point L) (i j : Axis) :
    face (reflect p A c) x i j = face (A c) (p-x-stepVec L i-stepVec L j) i j := by
  simp only [face,reflect_apply]
  have h (a b : Point L) : p-(x+a)-b = p-x-a-b := by abel
  rw [h,h,show p-x-stepVec L j-stepVec L i = p-x-stepVec L i-stepVec L j by abel,
    sub_add_cancel,show p-x-stepVec L i-stepVec L j+stepVec L i = p-x-stepVec L j by abel]
  ring

theorem form_reflect (p : Point L) (A B : Config L) :
    form (reflect p A) (reflect p B) = form A B := by
  apply sum_congr rfl
  intro c _
  unfold Fourier.energy
  congr 1
  rw [sum_comm (s:=univ) (t:=univ),sum_comm (f:=fun x i =>
    ∑ j, face (A c) x i j * face (B c) x i j)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_comm (f:=fun x j => face (A c) x i j * face (B c) x i j)]
  apply sum_congr rfl
  intro j _
  simp only [face_reflect]
  let f := fun x => p-x-stepVec L i-stepVec L j
  have d : Function.Involutive f := by intro x; unfold f; abel
  exact Equiv.sum_comp d.toPerm (fun x => face (A c) x i j * face (B c) x i j)

theorem reflection_tests (p : Point L) : MaxwellTests ((law L).map (reflect p)) := by
  intro F h
  have u : onCurls (F.comp (reflect p)) := by
    intro A a
    apply h
    intro c x i j
    exact (face_reflect p A c x i j).trans (a c _ _ _)
  obtain ⟨m,B,r,b⟩ := law_tests L _ u
  have z := (reflect p).continuous.measurable.aemeasurable (μ:=law L)
  refine ⟨?_,reflect p B,?_,?_⟩
  · rw [integral_map z F.continuous.aestronglyMeasurable]; exact m
  · intro A
    rw [← form_reflect p A,reflect_twice,r,ContinuousLinearMap.comp_apply,reflect_twice]
  rw [integral_map z (show Continuous (fun A => F A * F A) from
    F.continuous.mul F.continuous).aestronglyMeasurable]
  exact b

theorem reflect_flux (p : Point L) :
    ((law L).map (reflect p)).map (curvature L) = (law L).map (curvature L) := by
  letI : IsGaussian ((law L).map (reflect p)) :=
    (IsGaussian.hasGaussianLaw_id.map (reflect p)).isGaussian_map
  exact (reflection_tests p).flux

#print axioms form_reflect
#print axioms reflection_tests
#print axioms reflect_flux
end YMCS.Curvature.Block.Clover
end
