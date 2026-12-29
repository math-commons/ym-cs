import CylinderMap

/-!
# Symmetry and the semigroup law from the reflected kernel
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

variable {T₀ : ℝ≥0 → E →L[ℂ] E}

lemma Acts.zero (t : Acts φ T₀) (h : Realizes l φ) : T₀ 0 = ContinuousLinearMap.id ℂ E := by
  apply ContinuousLinearMap.ext_on h.dense
  rintro _ ⟨x,rfl⟩
  rw [t.2,advance_zero];rfl

lemma Acts.add (t : Acts φ T₀) (h : Realizes l φ) (u v : ℝ≥0) :
    T₀ (u+v) = (T₀ u).comp (T₀ v) := by
  apply ContinuousLinearMap.ext_on h.dense
  rintro _ ⟨x,rfl⟩
  rw [ContinuousLinearMap.comp_apply,t.2,t.2,t.2,advance_add,add_comm]

lemma Acts.symmetry [CompleteSpace E] (t : Acts φ T₀) (h : Realizes l φ) (u : ℝ≥0) :
    T₀ u = ContinuousLinearMap.adjoint (T₀ u) := by
  apply ContinuousLinearMap.ext_on h.dense
  rintro _ ⟨x,rfl⟩
  apply ext_inner_right ℂ
  suffices innerSL ℂ (T₀ u (φ x)) = innerSL ℂ (ContinuousLinearMap.adjoint (T₀ u) (φ x)) from
    fun y => DFunLike.congr_fun this y
  apply ContinuousLinearMap.ext_on h.dense
  rintro _ ⟨y,rfl⟩
  rw [innerSL_apply_apply,innerSL_apply_apply,ContinuousLinearMap.adjoint_inner_left,
    t.2,t.2,h.inner,h.inner]
  simpa only [advance_zero,zero_add] using kernel_time l y x 0 u

def flow [CompleteSpace E] (t : Acts φ T₀) (h : Realizes l φ) : CommonTime.Flow E where
  T := T₀
  start x := by rw [t.zero h];rfl
  law u v x := by rw [t.add h];rfl
  contract u x := (ContinuousLinearMap.le_of_opNorm_le _ (t.1 u) _).trans_eq (one_mul _)
  symm u x y := by
    conv => lhs; rw [t.symmetry h]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

lemma generates (A : CommonTime.Flow E) (h : Realizes l φ) : CommonTime.generates A φ := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  refine h.dense.mono (Submodule.span_mono ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,0),A.start _⟩

#print axioms Acts.zero
#print axioms Acts.add
#print axioms Acts.symmetry
#print axioms generates

end YMCS.Marked.InfiniteBox.Cylinder
