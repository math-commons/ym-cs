import WickShift
/-!
# Evaluation on a shifted Gaussian pushforward with an arbitrary background space
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace Matrix
namespace YMCS.CloverTail.Moments
open YMCS.Curvature.Block.Matching
open YMCS.CloverTail.Gaussian
variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Mat (ι : Type) := Matrix ι ι ℝ

/-- Only the difference from the value at zero is prescribed. -/
structure Form (P : E → ι → ℝ) (X : Mat ι) (f : E → ℝ) : Prop where
  symm : Xᵀ = X
  val : ∀ z, f z - f 0 = quad X (P z)

variable {P : E → ι → ℝ} {Q : F → ι → ℝ} {K X Y S C : Mat ι} {f g h : E → ℝ}

lemma quad_zero (X : Mat ι) : quad X 0 = 0 := by simp [quad]

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]
lemma Form.recenter (r : Form P X f) : Form P X (fun x => f x - f 0) :=
  ⟨r.symm,fun z => by rw [sub_self,sub_zero,r.val]⟩

lemma Form.pull (r : Form P X f) (a : F → E) (z : a 0 = 0)
    (d : ∀ w, P (a w) = Q w) : Form Q X (fun x => f (a x)) :=
  ⟨r.symm,fun w => by rw [z,r.val,d]⟩

lemma Form.scale (r : Form P X f) (c : ℝ) : Form P (c • X) (fun x => c * f x) :=
  ⟨by rw [Matrix.transpose_smul,r.symm],fun z => by rw [← mul_sub,r.val,quad_smul]⟩

lemma Form.add (r : Form P X f) (s : Form P Y g) :
    Form P (X+Y) (fun z => f z + g z) :=
  ⟨by rw [Matrix.transpose_add,r.symm,s.symm],fun z => by
    rw [quad_add,← r.val,← s.val]; ring⟩

end

/-- Precisely the three expectations that occur in a conditional update. -/
structure Evaluation (μ : Average E) (P : E → ι → ℝ) (C : Mat ι) (a : ι → ℝ) : Prop where
  symm : Cᵀ = C
  mean : ∀ {X : Mat ι} {f : E → ℝ}, Form P X f →
    μ.eval f = f 0 + quad X a + (X*C).trace
  cov : ∀ {X Y : Mat ι} {f g : E → ℝ}, Form P X f → Form P Y g →
    μ.cov f g = 2 * (X*C*Y*C).trace + quad (pair X Y C) a
  third : ∀ {K X Y : Mat ι} {h f g : E → ℝ}, Form P K h → Form P X f → Form P Y g →
    μ.third h f g = tri K X Y C C C + quad (tree K X Y C) a

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

theorem push (μ : Average E) (V : ι → Z) (a : ι → ℝ) (B : Z → E)
    (law : ∀ f, μ.eval f = ∫ z, f (B z) ∂stdGaussian Z)
    (p : ∀ z, P (B z) = a + read V z) :
    Evaluation μ P (gram V) a := by
  have m {X : Mat ι} {f : E → ℝ} (d : Form P X f) :
      (fun z => f (B z)) = onNoise V a X (f 0) := by
    funext z
    rw [onNoise,← p,← d.val]
    ring
  let ν := Average.gaussian (stdGaussian Z)
  have e (f : E → ℝ) : μ.eval f = ν.eval (fun z => f (B z)) := law f
  have s (f g : E → ℝ) : μ.cov f g = ν.cov (fun z => f (B z)) (fun z => g (B z)) := by
    simp only [Average.cov,e]
  have t (h f g : E → ℝ) :
      μ.third h f g = ν.third (fun z => h (B z)) (fun z => f (B z)) (fun z => g (B z)) := by
    simp only [Average.third,s,e]
  refine ⟨gram_symm V,?_,?_,?_⟩
  · intro X f x
    rw [e,m x]
    exact noise_mean V a _ x.symm
  · intro X Y f g x y
    rw [s,m x,m y]
    exact noise_cov V a _ _ x.symm y.symm
  · intro K X Y h f g k x y
    rw [t,m k,m x,m y]
    exact noise_third V a _ _ _ k.symm x.symm y.symm

theorem of_coordinates (μ : Average E) (V : ι → Z →L[ℝ] ℝ) (a : ι → ℝ) (B : Z → E)
    (law : ∀ f, μ.eval f = ∫ z, f (B z) ∂stdGaussian Z)
    (p : ∀ z i, P (B z) i = a i + V i z)
    (c : ∀ i j, C i j = ∫ z, V i z * V j z ∂stdGaussian Z) :
    Evaluation μ P C a := by
  let W := fun i => (InnerProductSpace.toDual ℝ Z).symm (V i)
  have e : C = gram W := by
    ext i j
    rw [c]
    have d := YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.gaussian_inner (W i) (W j)
    simpa only [gram,Matrix.of_apply,W,InnerProductSpace.toDual_symm_apply] using d
  rw [e]
  apply push μ W a B law
  intro z
  ext i
  simp only [p,Pi.add_apply,read,W,InnerProductSpace.toDual_symm_apply]

#print axioms push
#print axioms of_coordinates

end YMCS.CloverTail.Moments
end
