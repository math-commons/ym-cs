import ClusterCheck

/-!
# Stability of a strict form comparison in any finite size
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
abbrev TableOf (m : ℕ) := Fin m → Fin m → ℂ
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

def Strict (μ δ : ℝ) (X Y : TableOf m) :=
  ∀ b : Fin m → ℂ, ‖b‖ = 1 → δ + exp (-μ)^2 * quad X b < quad Y b

def Test (l : ℕ) (μ : ℝ) (W : Fin m → StateWord) :=
  Strict μ 0 (atShift l W 0) (atShift l W 1)

def Witness (l m : ℕ) (μ : ℝ) :=
  ∃ W : Fin m → Trial, Test l μ (word ∘ W)

variable {ι : Type} {J : Filter ι} {X₁ X₂ : ι → TableOf m} {δ₀ : ι → ℝ}

theorem Strict.stable (b : Strict μ δ L₀ L₁) (v : Tendsto δ₀ J (𝓝 δ))
    (x : ∀ i j, Tendsto (fun a => X₁ a i j) J (𝓝 (L₀ i j)))
    (y : ∀ i j, Tendsto (fun a => X₂ a i j) J (𝓝 (L₁ i j))) :
    ∀ᶠ a in J, Strict μ (δ₀ a) (X₁ a) (X₂ a) := by
  by_contra h
  let D := J ⊓ 𝓟 {a | ¬ Strict μ (δ₀ a) (X₁ a) (X₂ a)}
  haveI : D.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
  have t : ∀ᶠ a in D, ∃ z, ‖z‖ = 1 ∧ quad (X₂ a) z ≤ δ₀ a + exp (-μ)^2 * quad (X₁ a) z := by
    refine eventually_inf_principal.mpr (.of_forall fun a e => ?_)
    simpa only [Set.mem_setOf_eq,Strict,not_forall,not_lt,exists_prop] using e
  obtain ⟨Z,z,p,u,k⟩ := compact_coeff t
  have e : (Ultrafilter.of D : Filter ι) ≤ J := (Ultrafilter.of_le _).trans inf_le_left
  have i := quad_limit (A:=X₁) u fun i j => (x i j).mono_left e
  have j := quad_limit (A:=X₂) u fun i j => (y i j).mono_left e
  exact (b z p).not_ge (le_of_tendsto_of_tendsto j
    ((v.mono_left e).add (i.const_mul _)) (k.filter_mono (Ultrafilter.of_le _)))

theorem Strict.margin (b : Strict μ 0 L₀ L₁) :
    ∃ δ, 0 < δ ∧ Strict μ δ L₀ L₁ := by
  obtain ⟨n,e⟩ := (b.stable (X₁:=fun _ => L₀) (X₂:=fun _ => L₁)
    cushion_zero (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)).exists
  exact ⟨_,cushion_pos n,e⟩

#print axioms Strict.stable
#print axioms Strict.margin

end YMCS.Marked.InfiniteBox.Inertia
