import MassSearch

/-!
# A simultaneous gap diagnostic on one mesh at a time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

variable {ι : Type*} {J : Filter ι} {N₀ : ι → ℕ} {B₀ : ι → Mesh 1}

theorem arbitrary_paths (s : Scalar l 1)
    (a : Tendsto (fun i => (B₀ i).a) J (𝓝 0))
    (b : Escape J (fun i => lengths (B₀ i))) : TracksPlane l J B₀ := by
  intro m P h
  exact Discrete.joint_all (O:=fun i => roundedObservation (B₀ i) P.pos)
    s P.labels h a (rounding_tracks a tendsto_const_nhds) b

theorem common_cubes (s : Scalar l r) :
    ∃ K : ℕ → ℕ, ∀ B : ℕ → ℕ, (∀ᶠ n in atTop, K n ≤ B n) →
      TracksPlane l atTop (fun n => exactCube n (B n)) := by
  obtain ⟨K,c⟩ := cubic_limit s
  exact ⟨K,fun B b _ P h => c B b _ _ _ h tendsto_const_nhds⟩

theorem TracksPlane.zero_iff [J.NeBot] (q : TracksPlane l J B₀) (s : Scalar l r)
    (v : Tendsto N₀ J atTop) {u : ℕ → Trial} (a : Function.Surjective u) (g : Theory l A φ)
    (p : 0 < μ) :
    Tendsto (fun i => checkAt l u μ (B₀ i) (N₀ i)) J (𝓝 0) ↔ Gap A μ := by
  rw [g.gap μ p,← index_zero s a]
  exact ⟨tendsto_nhds_unique (q.scan v u μ),fun e => e ▸ q.scan v u μ⟩

theorem simultaneous (s : Scalar l 1) (h : Survives l)
    (a : Tendsto (fun i => (B₀ i).a) J (𝓝 0)) (b : Escape J (fun i => lengths (B₀ i)))
    (v : Tendsto N₀ J atTop) {u : ℕ → Trial} (e : Function.Surjective u) (μ : ℝ) :
    ∃ z : ℝ, Tendsto (fun i => checkAt l u μ (B₀ i) (N₀ i)) J (𝓝 z) ∧
      (z = 0 ↔ μ ≤ gap l) ∧ (0 < z ↔ gap l < μ) :=
  ⟨_,TracksPlane.scan (arbitrary_paths s a b) v u μ,(index_zero s e).trans (threshold s h),
    index_pos s h e⟩

#print axioms arbitrary_paths
#print axioms common_cubes
#print axioms TracksPlane.zero_iff
#print axioms simultaneous

end YMCS.Marked.InfiniteBox.Mass
