import OffsetBand

/-!
# Spatial differences preserve every commuting symmetric power bound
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

open Doubling (Controlled Symmetric)
variable {R : E →L[ℂ] E}

abbrev Factor := {u : Period // 0 < ‖flat u‖} × ℂ

def applyCuts (U : Period → E →L[ℂ] E) : List Factor → E → E
  | [],x => x
  | (u,z)::xs,x => applyCuts U xs (cut U u z x)

variable [CompleteSpace E]

lemma closed_test (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    {V₀ : Submodule ℂ E} (v : ∀ u, Stable U u V₀) (c : IsClosed (V₀ : Set E))
    (d : excited A w₁) (xs : List Factor) : applyCuts U xs w₁ ∈ V₀ ↔ w₁ ∈ V₀ := by
  induction xs generalizing w₁ with
  | nil => exact Iff.rfl
  | cons t xs ih =>
    obtain ⟨u,z⟩ := t
    rw [applyCuts,ih (excited_cut s h g u z d)]
    exact recover s h g u.property d (v _) (v _) c z

theorem preserves (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (q : Symmetric R) (p : 0 ≤ C) (b : ∀ u, Commute R (U u))
    (d : excited A w₁) (xs : List Factor) :
    Controlled R C (applyCuts U xs w₁) ↔ Controlled R C w₁ :=
  closed_test s h g (fun u => band_stable h g (b u) C) (band_closed q p) d xs

lemma remove (s : Scalar l r) (h : Action φ U) (g : Theory l A φ) (u : Period) (x : E) :
    cut U u 1 (x-vacuumPart A x) = U u x-x := by
  rw [cut,one_smul,map_sub,stationary s h g _ (vac_fixed A x)]
  abel

theorem same_support (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (q : Symmetric R) (p : 0 ≤ C) (b : ∀ u, Commute R (U u))
    (a : 0 < ‖flat u‖) (x : E) :
    Controlled R C (U u x - x) ↔ Controlled R C (x - vacuumPart A x) := by
  rw [← remove s h g]
  exact preserves s h g q p b (vac_rest A x) [(⟨u,a⟩,1)]

theorem time_band (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : 0 < ‖flat u‖) (x : E) (t : ℝ≥0) (p : 0 ≤ C) :
    Controlled (A.T t) C (U u x - x) ↔ Controlled (A.T t) C (x - vacuumPart A x) :=
  same_support s h g (A.symm t) p
    (fun v => ContinuousLinearMap.ext fun y => (h.time g v t y).symm) a x

#print axioms closed_test
#print axioms preserves
#print axioms remove
#print axioms same_support
#print axioms time_band

end YMCS.Marked.InfiniteBox.Inertia.Offset
