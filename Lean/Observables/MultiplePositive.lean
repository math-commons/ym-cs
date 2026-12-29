import MultipleShift

/-!
# Positive stationary coordinates act by positive operators
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

lemma Represents.positive (e : Represents A φ R₀) (g : Theory l A φ) (h : Cone A φ b₀)
    (x : E) : 0 ≤ ⟪R₀ b₀ x,x⟫_ℂ := by
  have d : DenseRange (run φ) := run_dense g
  refine d.induction_on x (isClosed_le continuous_const
    ((R₀ b₀).continuous.inner continuous_id)) fun u => ?_
  rw [← inner_conj_symm,e,inner_conj_symm]
  exact h u

lemma Represents.symm (e : Represents A φ R₀) (g : Theory l A φ) (h : Cone A φ b₀) :
    (R₀ b₀).toLinearMap.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  have j := (Complex.nonneg_iff.mp (e.positive g h x)).2
  change conj ⟪R₀ b₀ x,x⟫_ℂ = _
  exact Complex.ext rfl (by rw [Complex.conj_im,← j,neg_zero]; exact j)

omit [CompleteSpace E] in
lemma next_nonzero {S : E →L[ℂ] E}
    (h : S.toLinearMap.IsSymmetric) {x : E} (i : S x ≠ 0) : S (S x) ≠ 0 := by
  intro w
  have e : ⟪S x,S x⟫_ℂ = ⟪x,S (S x)⟫_ℂ := h x (S x)
  rw [w,inner_zero_right,inner_self_eq_zero] at e
  exact i e

lemma Represents.persists (e : Represents A φ R₀) (g : Theory l A φ) (h : Cone A φ b₀)
    (i : invariant A b₀) (j : b₀ ≠ 0) (n : ℕ) :
    (R₀ b₀)^[n+1] (φ empty) ≠ 0 := by
  induction n with
  | zero => change R₀ b₀ (φ empty) ≠ 0; rwa [e.unit g i]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at ih ⊢
    rw [Function.iterate_succ_apply']
    exact next_nonzero (e.symm g h) ih

#print axioms Represents.positive
#print axioms Represents.symm
#print axioms next_nonzero
#print axioms Represents.persists

end YMCS.Marked.InfiniteBox.Multiples
