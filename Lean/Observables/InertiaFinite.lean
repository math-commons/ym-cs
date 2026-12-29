import InertiaLattice

/-!
# Finite-cutoff criteria for the stationary dimension and the sharp exponent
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

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

def CountAt (l m : ℕ) (μ : ℝ) (J : Filter ι) (B₀ : ι → Mesh 1) :=
  ∃ (W : Fin m → Trial) (δ : ℝ), 0 < δ ∧ ∃ᶠ i in J, Margin l μ δ (word ∘ W) (B₀ i)

def RowAt (l m : ℕ) (μ : ℝ) (J : Filter ι) (B₀ : ι → Mesh 1) :=
  ∃ (w : Trial) (n : ℕ) (δ : ℝ), 0 < δ ∧ ∃ᶠ i in J, Margin l μ δ (row m (word w) n) (B₀ i)

variable [J.NeBot]

theorem bare_iff (q : TracksPlane l J B₀) : CountAt l m μ J B₀ ↔ Witness l m μ :=
  exists_congr fun _ => (margin_iff q).symm

theorem bare_row (q : TracksPlane l J B₀) : RowAt l m μ J B₀ ↔ OneRow l m μ :=
  exists_congr fun _ => exists_congr fun _ => (margin_iff q).symm

theorem finite_count [CompleteSpace E] (q : TracksPlane l J B₀) (s : Scalar l r)
    (g : Theory l A φ) (v : 0 < μ) :
    CountAt l m μ J B₀ ↔ m ≤ Module.finrank ℂ (fixedSpace A) ∨ ¬ Gap A μ :=
  (bare_iff q).trans (dichotomy s g v)

theorem finite_row (q : TracksPlane l J B₀) (s : Scalar l r) (h : Survives l) (v : 0 < μ) :
    RowAt l (r^2+1) μ J B₀ ↔ Mass.gap l < μ :=
  (bare_row q).trans (mass_test s h v)

theorem two_copies (s : Scalar l 1) (h : Survives l) (v : 0 < μ)
    (a : Tendsto (fun i => (B₀ i).a) J (𝓝 0)) (b : Escape J (fun i => lengths (B₀ i))) :
    RowAt l 2 μ J B₀ ↔ Mass.gap l < μ :=
  finite_row (arbitrary_paths s a b) s h v

#print axioms bare_iff
#print axioms bare_row
#print axioms finite_count
#print axioms finite_row
#print axioms two_copies

end YMCS.Marked.InfiniteBox.Inertia
