import ParityWilsonHarmonic
import ParityGaussianPolynomial
import SchurPrimitive
/-!
# The full bare Wilson insertion descends to plaquette curls

In the projective chart the coefficient includes the factor one half
of the Hessian. The argument treats every periodic closed field,
including harmonic components in every color and direction.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open Matching
variable {L : ℕ+}

def pack (N : Shape) : Fields N →L[ℝ] Vars N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A i => A i.2 i.1.1 i.1.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Coefficient of order two in the normalized imaginary determinant
along the ray of link velocities. -/
def quadratic (N : Shape) (A : Fields N) :=
  D₂ odd 0 (pack N A) (pack N A) / 2

theorem quadratic_poly (N : Shape) : Poly (quadratic N) := by
  let T := D₂ (odd (N:=N)) 0
  let j := pack N
  let f := fun i : AngleSlot N => fun A : Fields N => j A i * T (j A) (unit i)
  have e : quadratic N = fun A => (∑ i, f i A) * (2:ℝ)⁻¹ := by
    funext A
    change T (j A) (j A) / 2 = _
    have a := congrArg (T (j A)) (split_inputs (j A))
    rw [map_sum] at a
    simpa only [div_eq_mul_inv,f,map_smul,smul_eq_mul] using
      congrArg (· * (2:ℝ)⁻¹) a.symm
  rw [e]
  refine (Poly.sum univ f ?_).mul (.const _)
  intro i _
  exact (Poly.lin ((ContinuousLinearMap.proj i).comp j)).mul
    (Poly.lin (((ContinuousLinearMap.apply ℝ ℝ (unit i)).comp T).comp j))

theorem flat_right (u : Vars (cube L)) (A : Config L) (h : Fourier.flat A) :
    D₂ odd 0 u (pack (cube L) A) = 0 := by
  let Y := ground (cube L) A
  have v (c : Axis) : ∃ f : Point L → ℝ, ∀ z i, Y c z i = gradientAt f z i := by
    apply primitive
    · intro z i j
      have t := h c z i j
      have a (p k) : Y c p k = A c p k - mean (M:=cube L) A c k := rfl
      simp only [Fourier.face,a] at *
      linarith only [t]
    intro i
    have a := mean_ground (M:=cube L) A c i
    rw [mean] at a
    exact (div_eq_zero_iff.mp a).resolve_right (by positivity)
  choose f hf using v
  let q := fun z c => f c z
  have e : pack (cube L) A =
      constant (mean (M:=cube L) A) - Infinitesimal.gradient q := by
    funext i
    have t := hf i.2 i.1.1 i.1.2
    change A i.2 i.1.1 i.1.2 - mean (M:=cube L) A i.2 i.1.2 =
      q (Torus.step i.1.1 i.1.2) i.2 - q i.1.1 i.2 at t
    change A i.2 i.1.1 i.1.2 = mean (M:=cube L) A i.2 i.1.2 -
      (q i.1.1 i.2 - q (Torus.step i.1.1 i.1.2) i.2)
    linarith
  rw [e,map_sub,harmonic,transverse,sub_zero]

theorem on_curls (A B : Config L) (e : curvature L A = curvature L B) :
    quadratic (cube L) A = quadratic (cube L) B := by
  have k : curvature L (A-B) = 0 := by rw [map_sub,e,sub_self]
  have t : Fourier.flat (A-B) :=
    fun c x i j => congrFun (congrFun (congrFun (congrFun k c) x) i) j
  let U := pack (cube L) A
  let V := pack (cube L) B
  have z (u : Vars (cube L)) : D₂ odd 0 u U = D₂ odd 0 u V := by
    have a := flat_right u (A-B) t
    rw [map_sub,map_sub] at a
    exact sub_eq_zero.mp a
  have y : D₂ odd 0 U V = D₂ odd 0 V U :=
    odd_smooth.isSymmSndFDerivAt_of_omega U V
  exact congrArg (· / 2) (((z U).trans y).trans (z V))

theorem curl_section (L : ℕ+) :
    ∃ P : Flux L →L[ℝ] Config L, ∀ A, curvature L (P (curvature L A)) = curvature L A := by
  let f := (Fourier.curvature L).toLinearMap
  obtain ⟨s,g⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,h⟩ := s.exists_extend
  refine ⟨t.toContinuousLinearMap,fun A => ?_⟩
  have p : t (f A) = s (f.rangeRestrict A) := LinearMap.congr_fun h (f.rangeRestrict A)
  change f (t (f A)) = f A
  rw [p]
  exact congrArg Subtype.val (LinearMap.congr_fun g (f.rangeRestrict A))

theorem flux_form (L : ℕ+) :
    ∃ H : Flux L → ℝ, Poly H ∧ ∀ A, quadratic (cube L) A = H (curvature L A) := by
  obtain ⟨P,h⟩ := curl_section L
  exact ⟨_,(quadratic_poly _).pull P,fun A => on_curls _ _ (h A).symm⟩

#print axioms quadratic_poly
#print axioms flat_right
#print axioms on_curls
#print axioms flux_form
end YMCS.Curvature.Block.Wilson
end
