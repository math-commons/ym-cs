import InertiaUpper

/-!
# Selecting words with independent stationary projections
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

theorem selection [CompleteSpace E] (g : Theory l A φ) (b : m ≤ Module.finrank ℂ (fixedSpace A)) :
    ∃ W : Fin m → StateWord, LinearIndependent ℂ (fun i => vacuumPart A (φ (W i))) := by
  by_cases h : m = 0
  · subst m
    exact ⟨Fin.elim0,Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 i⟩
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  let P := (fixedSpace A).orthogonalProjectionOnto
  have u : Function.Surjective P := fun z =>
    ⟨z,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z⟩
  by_contra e
  suffices Module.finrank ℂ (fixedSpace A) ≤ m-1 by omega
  refine (finite_image P u g.products.dense (r:=m-1) ?_).2
  intro k y W a
  let i := Fin.castLEEmb (show m ≤ k by omega)
  refine e ⟨W ∘ i,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro z t j
  refine Fintype.linearIndependent_iff.mp (a.comp i i.injective) z ?_ j
  apply (fixedSpace A).subtype_injective
  rw [map_sum,map_zero]
  simp only [map_smul]
  exact t

def gramOf (X : Fin m → E) : TableOf m := fun i j => ⟪X j,X i⟫_ℂ

lemma norm_form (X : Fin m → E) (z : Fin m → ℂ) :
    quad (gramOf X) z = ‖∑ i, z i • X i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  simp only [inner_sum,sum_inner,Finset.mul_sum,inner_smul_right,inner_smul_left]
  unfold quad gramOf
  refine congrArg Complex.re (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
  ring

lemma strict_gram (v : 0 < μ) {X : Fin m → E} (a : LinearIndependent ℂ X) :
    Strict μ 0 (gramOf X) (gramOf X) := by
  intro z e
  have h : ∑ i, z i • X i ≠ 0 := by
    intro q
    have t := funext (Fintype.linearIndependent_iff.mp a z q)
    have d : z = 0 := t
    simp [d] at e
  rw [zero_add,norm_form]
  exact mul_lt_of_lt_one_left (by positivity)
    (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr v)) (by decide))

#print axioms selection
#print axioms norm_form
#print axioms strict_gram

end YMCS.Marked.InfiniteBox.Inertia
