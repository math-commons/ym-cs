import OffsetCriterion

/-!
# Recovering a vector from a filtered spatial translate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia.Offset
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

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

def Stable (U : Period → E →L[ℂ] E) (u : Period) (V : Submodule ℂ E) :=
  ∀ x ∈ V, U u x ∈ V

def cut (U : Period → E →L[ℂ] E) (u : Period) (z : ℂ) (x : E) :=
  U u x - z • x

lemma excited_move [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (u : Period) (a : excited A w₁) : excited A (U u w₁) := by
  intro y e
  have d := difference s h g u w₁ _ e
  rwa [_root_.inner_sub_right,a _ e,sub_zero] at d

lemma excited_cut [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (u : Period) (z : ℂ) (a : excited A w₁) : excited A (cut U u z w₁) := by
  intro y e
  rw [cut,_root_.inner_sub_right,excited_move s h g u a _ e,inner_smul_right,a _ e,
    mul_zero,sub_self]

lemma leaves_back (a : 0 < ‖flat u‖) : 0 < ‖flat (-u)‖ := by
  have e : flat (-u) = -(flat u) := by
    funext i
    by_cases b : i = 2 <;> simp [Space.flat,b]
  rwa [e,norm_neg]

lemma flat_decay [CompleteSpace E] (s : Scalar l r) (h : Action φ U)
    (g : Theory l A φ) (a : 0 < ‖flat u‖) (b : excited A w₁) (y : E)
    (p : ∀ n : ℕ, ‖⟪y,w₁⟫_ℂ‖ ≤ ‖⟪y,U (n • u) w₁⟫_ℂ‖) : ⟪y,w₁⟫_ℂ = 0 := by
  have t := (mixing s h g (γ:=fun n : ℕ => n • u) (leaves a) w₁ y).norm
  rw [vac_null b,inner_zero_right,norm_zero] at t
  exact norm_le_zero_iff.mp (ge_of_tendsto' t p)

variable {V₀ : Submodule ℂ E} {ζ : ℂ}

lemma stable_iterate (h : Action φ U) (g : Theory l A φ) (v : Stable U u V₀)
    (p : w₁ ∈ V₀) (n : ℕ) : U (n • u) w₁ ∈ V₀ := by
  induction n with
  | zero => rwa [zero_smul,h.zero g.products]
  | succ n ih =>
    rw [succ_nsmul,add_comm,h.add g.products]
    exact v _ ih

#print axioms excited_move
#print axioms excited_cut
#print axioms leaves_back
#print axioms flat_decay
#print axioms stable_iterate

end YMCS.Marked.InfiniteBox.Inertia.Offset
