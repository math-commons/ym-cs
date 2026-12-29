import InertiaStable

/-!
# Positive witnesses project to independent stationary states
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

lemma normal_relation {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {v : Fin m → B}
    (a : ¬ LinearIndependent ℂ v) :
    ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧ ∑ i, z i • v i = 0 := by
  obtain ⟨b,t,i,p⟩ := Fintype.not_linearIndependent_iff.mp a
  have e : b ≠ 0 := fun h => p (congrFun h i)
  let c := (‖b‖:ℂ)⁻¹
  refine ⟨c • b,?_,?_⟩
  · rw [norm_smul,show ‖c‖ = ‖b‖⁻¹ by simp [c],inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,t,smul_zero]

variable [CompleteSpace E]

theorem Test.independent (g : Theory l A φ) (q : Gap A μ) (e : Test l μ W) :
    LinearIndependent ℂ (fun i => vacuumPart A (φ (W i))) := by
  by_contra a
  obtain ⟨z,t,j⟩ := normal_relation a
  let x := ∑ i, z i • φ (W i)
  have b : vacuumPart A x = 0 := by simp only [x,map_sum,map_smul,j]
  have i := vac_rest A x
  rw [b,sub_zero] at i
  have y := e z t
  rw [zero_add,read_quad g,read_quad g,Nat.cast_zero,A.start,← mul_pow] at y
  exact y.not_ge (pow_le_pow_left₀ (norm_nonneg _) (by simpa [x] using q x i (1:ℝ≥0)) 2)

theorem Test.upper (s : Scalar l r) (g : Theory l A φ) (q : Gap A μ) (e : Test l μ W) :
    m ≤ Module.finrank ℂ (fixedSpace A) := by
  haveI := (g.vacuum_dimension s).1
  let Y : Fin m → fixedSpace A := fun i => ⟨_,(fixed_iff _).mpr (vac_fixed A (φ (W i)))⟩
  have i : LinearIndependent ℂ Y :=
    LinearIndependent.of_comp (fixedSpace A).subtype (e.independent g q)
  simpa using i.fintype_card_le_finrank

theorem Witness.upper (s : Scalar l r) (g : Theory l A φ) (q : Gap A μ) (e : Witness l m μ) :
    m ≤ Module.finrank ℂ (fixedSpace A) := by
  obtain ⟨_,b⟩ := e
  exact b.upper s g q

#print axioms normal_relation
#print axioms Test.independent
#print axioms Test.upper
#print axioms Witness.upper

end YMCS.Marked.InfiniteBox.Inertia
