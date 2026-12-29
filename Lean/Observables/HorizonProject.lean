import HorizonAction

/-!
# Stationary projection and the uniform time remainder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

variable [CompleteSpace E]

def vacuumPart (A : CommonTime.Flow E) : E →L[ℂ] E := by
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  exact (fixedSpace A).starProjection

lemma vac_fixed (A : CommonTime.Flow E) (x : E) : invariant A (vacuumPart A x) := by
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  exact (fixed_iff _).mp ((fixedSpace A).starProjection_apply_mem x)

lemma vac_proj (A : CommonTime.Flow E) (x : E) :
    vacuumPart A x = x ↔ invariant A x := by
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.trans (fixed_iff x)

lemma vac_bound (A : CommonTime.Flow E) (x : E) : ‖vacuumPart A x‖ ≤ ‖x‖ := by
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  exact (fixedSpace A).norm_starProjection_apply_le x

lemma vac_rest (A : CommonTime.Flow E) (x : E) : excited A (x-vacuumPart A x) := by
  haveI : IsClosed (fixedSpace A : Set E) := fixed_closed A
  haveI : CompleteSpace (fixedSpace A) := IsClosed.completeSpace_coe
  intro y e
  exact (Submodule.mem_orthogonal (fixedSpace A) _).mp
    (Submodule.sub_starProjection_mem_orthogonal x) y ((fixed_iff y).mpr e)

lemma vac_null (h : excited A w₁) : vacuumPart A w₁ = 0 := by
  have y := vac_rest A w₁ _ (vac_fixed A w₁)
  rw [_root_.inner_sub_right,h _ (vac_fixed A w₁),zero_sub,neg_eq_zero] at y
  exact inner_self_eq_zero.mp y

lemma vac_decay (h : Gap A μ) (x : E) (t : ℝ≥0) :
    ‖A.T t x-vacuumPart A x‖ ≤ exp (-(t:ℝ)*μ)*‖x-vacuumPart A x‖ := by
  have v := h _ (vac_rest A x) t
  rwa [map_sub,vac_fixed A x t] at v

#print axioms vac_fixed
#print axioms vac_proj
#print axioms vac_bound
#print axioms vac_rest
#print axioms vac_null
#print axioms vac_decay

end YMCS.Marked.InfiniteBox.Space
