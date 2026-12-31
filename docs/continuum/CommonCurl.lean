import ParityScalarTarget
/-!
# The common microscopic curl coordinates of the signed comparison
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Classical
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

open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier (gaussian_inner)
open Transport
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core)

theorem noise_agrees (a : Space2 l v.w.M) :
    Route.highMap (v.form T) a = v.high T a.ofLp := by
  have e := (v.accepts T).choose_spec.2 0 a
  rw [map_zero,map_zero,zero_add,zero_add] at e
  exact e.symm

end Passage

namespace Linked
variable (t : Linked r X ρ initial h) (i j : Fin (h.n+1))

theorem back_comp (d : i ≤ j) (A : (t.edge j).first.Tangent) :
    t.back 0 i (Fin.zero_le _) (t.back i j d A) = t.back 0 j (Fin.zero_le _) A := by
  obtain ⟨x,hx⟩ := t.lifts j A
  have hi : t.Lifts i (t.back i j d A) x :=
    ⟨(t.back_eq i j d A x hx).symm,fun a b => hx.2 _ (lt_of_lt_of_le b d)⟩
  rw [t.back_eq 0 i _ _ x hi,t.back_eq 0 j _ _ x hx]

def microscopic (f : Face (t.edge 0).first.grid) : (t.edge j).first.Tangent →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := Assembly.Smoothing.MatrixData.diff (Transport.links (t.back 0 j (Fin.zero_le _) A)) f
    map_add' := by
      intro A B
      rw [map_add]
      rcases f with ⟨⟨⟨x,k⟩,c⟩,a⟩
      simp only [Assembly.Smoothing.MatrixData.diff,YMCS.Ward.Path.curl,Transport.links,asSpace,Pi.add_apply]
      ring
    map_smul' := by
      intro s A
      rw [map_smul]
      rcases f with ⟨⟨⟨x,k⟩,c⟩,a⟩
      simp only [Assembly.Smoothing.MatrixData.diff,YMCS.Ward.Path.curl,Transport.links,asSpace,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }

theorem common_input (d : i ≤ j) (A : (t.edge j).first.Tangent) (f : Face (t.edge 0).first.grid) :
    t.microscopic i f (t.back i j d A) = t.microscopic j f A :=
  congrArg (fun a => Assembly.Smoothing.MatrixData.diff (Transport.links a) f) (t.back_comp i j d A)

theorem common_stage (s : i.val+1 = j.val) (T : (t.edge i).Core)
    (A : (t.edge j).first.Tangent) (Y : Space2 l (t.edge i).w.M)
    (f : Face (t.edge 0).first.grid) :
    t.microscopic i f (lowLift (t.edge i).w.D (Frame.pullTangent (t.join i j s) A) +
      highLift ((t.edge i).form T) Y) =
      t.microscopic j f A + t.microscopic i f ((t.edge i).high T Y.ofLp) := by
  obtain ⟨x,g⟩ := t.lifts j A
  have d : i < j := Fin.lt_def.mpr (by omega)
  have a := t.back_eq i j d.le A x g
  rw [g.2 i d,t.exit_eq i j s,g.1] at a
  erw [map_add (t.microscopic i f),← a,t.common_input]
  exact congrArg (fun y => t.microscopic j f A + t.microscopic i f y)
    ((t.edge i).noise_agrees T Y)

#print axioms Passage.noise_agrees
#print axioms back_comp
#print axioms common_input
#print axioms common_stage

open InnerProductSpace
open YMCS.Torus.WilsonLoop.Marked.Ball (unpack)

section
local instance modeMeasure : MeasurableSpace (Space2 l M) := borel _
local instance modeBorel : BorelSpace (Space2 l M) := ⟨rfl⟩

lemma pulse_dot (u : Space2 l M) (k : Free l M) (c : Axis) :
    ⟪u, Slice.pulse k c⟫ = u k c := by
  rw [PiLp.inner_apply]
  rw [sum_eq_single k]
  · simp [Slice.pulse,Slice.unitAxis,YMCS.Torus.WilsonLoop.Marked.Ball.unpack,PiLp.single_apply]
  · intro j _ h
    simp [Slice.pulse,Ne.symm h]
  · simp

theorem noise_gram (f g : Space2 l M →L[ℝ] ℝ) :
    (∫ z, f z * g z ∂stdGaussian (Space2 l M)) =
      ∑ k, ∑ c, f (Slice.pulse k c) * g (Slice.pulse k c) := by
  let a := (toDual ℝ (Space2 l M)).symm f
  let b := (toDual ℝ (Space2 l M)).symm g
  have d : (∫ z, f z * g z ∂stdGaussian (Space2 l M)) = ⟪a,b⟫ := by
    simpa only [a,b,toDual_symm_apply] using gaussian_inner a b
  have u (k c) : f (Slice.pulse k c) = a k c :=
    toDual_symm_apply.symm.trans (pulse_dot a k c)
  have v (k c) : g (Slice.pulse k c) = b k c :=
    toDual_symm_apply.symm.trans (pulse_dot b k c)
  rw [d,PiLp.inner_apply]
  simp only [u,v,YMCS.Torus.WilsonLoop.Marked.Ball.unpack]

def inputMode (T : (t.edge j).Core) (f : Face (t.edge 0).first.grid) :
    Space2 l (t.edge j).w.M →L[ℝ] ℝ :=
  (t.microscopic j f).comp (Route.highMap ((t.edge j).form T))

theorem covariance_high (T : (t.edge j).Core) (x y : Face (t.edge 0).first.grid) :
    t.highCov j T x y = (t.frame 0).scale *
      (∫ a, t.inputMode j T x a * t.inputMode j T y a ∂stdGaussian (Space2 l (t.edge j).w.M)) := by
  rw [noise_gram]
  have d (k c f) : t.inputMode j T f (Slice.pulse k c) = t.columnCurl j T k c f := by
    rw [inputMode,ContinuousLinearMap.comp_apply]
    erw [(t.edge j).noise_agrees]
    rfl
  simp only [d]
  rfl
end

section
variable (ht : 0 < τ) (T : t.Cores)
def terminalMode (f : Face (t.edge 0).first.grid) : t.EndNoise ht T →L[ℝ] ℝ :=
  let j := Fin.last h.n
  ((t.microscopic j f).comp (Route.lowMap (t.edge j).w.D)).comp
    ((Frame.pullLinear (t.after j)).comp (terminal _ _))

theorem terminal_mode_eq (f : Face (t.edge 0).first.grid) (x : t.EndNoise ht T) :
    t.terminalMode ht T f x = t.endColumn ht T x f := by
  let j := Fin.last h.n
  exact congrArg (fun a => t.microscopic j f (lowLift (t.edge j).w.D a))
    (Frame.pullLinear_apply (t.after j) (terminal _ _ x))

lemma terminal_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f g : E →L[ℝ] ℝ) :
    (∫ z, f z * g z ∂stdGaussian E) =
      ∑ i, f (stdOrthonormalBasis ℝ E i) * g (stdOrthonormalBasis ℝ E i) := by
  let a := (toDual ℝ E).symm f
  let b := (toDual ℝ E).symm g
  have d : (∫ z, f z * g z ∂stdGaussian E) = ⟪a,b⟫ := by
    simpa only [a,b,toDual_symm_apply] using gaussian_inner a b
  rw [d,← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner a b]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm b _]
  simp only [a,b,toDual_symm_apply]

local instance lastMeasure : MeasurableSpace (t.EndNoise ht T) := borel _
local instance lastBorel : BorelSpace (t.EndNoise ht T) := ⟨rfl⟩

theorem covariance_terminal (x y : Face (t.edge 0).first.grid) :
    t.endCov ht T x y = (t.frame 0).scale *
      (∫ a, t.terminalMode ht T x a * t.terminalMode ht T y a ∂stdGaussian (t.EndNoise ht T)) := by
  rw [terminal_gram]
  simp only [terminal_mode_eq,endCov]

end
#print axioms covariance_high
#print axioms covariance_terminal

end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
