import ThreeMassInfimum

/-!
# A clipped joint lattice test from three time separations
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

def excess3 (μ : ℝ) (f : ℕ → ℝ) := f 2 - f 4 - exp (-μ)^2 * (f 0 - f 2)

def index3 (l : ℕ) (u : ℕ → Trial) (μ : ℝ) :=
  ceilingOf (fun j => excess3 μ (response l (word (u j))))

theorem index3_zero {u : ℕ → Trial} (a : Function.Surjective u) :
    index3 l u μ = 0 ↔ Three l μ := by
  constructor
  · intro q w
    obtain ⟨j,rfl⟩ := a w
    exact le_of_not_gt fun e => q.not_gt ((ceiling_pos _).mpr ⟨j,sub_pos.mpr e⟩)
  intro q
  apply le_antisymm _ (ceiling_nn _)
  refine le_of_not_gt fun b => ?_
  obtain ⟨j,e⟩ := (ceiling_pos _).mp b
  exact (q (u j)).not_gt (sub_pos.mp e)

theorem index3_pos (s : Scalar l r) (h : Survives l) {u : ℕ → Trial}
    (a : Function.Surjective u) (v : 0 < μ) : 0 < index3 l u μ ↔ gap l < μ := by
  rw [← not_le (a:=μ),← threshold s h,← three_iff s v,← index3_zero a]
  exact ⟨fun e => e.ne',fun e => lt_of_le_of_ne (ceiling_nn _) (Ne.symm e)⟩

def check3 (l : ℕ) (u : ℕ → Trial) (μ : ℝ) (w : Mesh 1) (n : ℕ) :=
  scan n fun j => excess3 μ (lattice l (word (u j)) w)

variable {ι : Type*} {J : Filter ι} {N₀ : ι → ℕ} {B₀ : ι → Mesh 1}

theorem TracksPlane.scan3 (q : TracksPlane l J B₀) (v : Tendsto N₀ J atTop)
    (u : ℕ → Trial) (μ : ℝ) :
    Tendsto (fun i => check3 l u μ (B₀ i) (N₀ i)) J (𝓝 (index3 l u μ)) := by
  refine scan_limit (a:=fun i j => excess3 μ (lattice l (word (u j)) (B₀ i))) v ?_
  intro j
  have e := q.single (word (u j))
  exact ((e 2).sub (e 4)).sub (((e 0).sub (e 2)).const_mul _)

theorem TracksPlane.pairs [J.NeBot] (q : TracksPlane l J B₀) (s : Scalar l r)
    (v : Tendsto N₀ J atTop) {u : ℕ → Trial} (a : Function.Surjective u) (p : 0 < μ) :
    Tendsto (fun i => check3 l u μ (B₀ i) (N₀ i)) J (𝓝 0) ↔ AllPairs l μ := by
  rw [pairs_iff s p,← three_iff s p,← index3_zero a]
  exact ⟨tendsto_nhds_unique (q.scan3 v u μ),fun e => e ▸ q.scan3 v u μ⟩

theorem simultaneous3 (s : Scalar l 1) (h : Survives l)
    (a : Tendsto (fun i => (B₀ i).a) J (𝓝 0)) (b : Escape J (fun i => lengths (B₀ i)))
    (v : Tendsto N₀ J atTop) {u : ℕ → Trial} (e : Function.Surjective u) (p : 0 < μ) :
    ∃ z : ℝ, Tendsto (fun i => check3 l u μ (B₀ i) (N₀ i)) J (𝓝 z) ∧
      (z = 0 ↔ μ ≤ gap l) ∧ (0 < z ↔ gap l < μ) :=
  ⟨_,TracksPlane.scan3 (arbitrary_paths s a b) v u μ,
    (index3_zero e).trans ((three_iff s p).trans (threshold s h)),index3_pos s h e p⟩

#print axioms index3_zero
#print axioms index3_pos
#print axioms TracksPlane.scan3
#print axioms TracksPlane.pairs
#print axioms simultaneous3

end YMCS.Marked.InfiniteBox.Mass
