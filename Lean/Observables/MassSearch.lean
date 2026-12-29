import MassTail

/-!
# A stable threshold test independent of the enumeration of rational words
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

def indexValue (l : ℕ) (u : ℕ → Trial) (μ : ℝ) :=
  ceilingOf (fun j => excess l μ (word (u j)))

theorem index_zero (s : Scalar l r) {u : ℕ → Trial} (a : Function.Surjective u) :
    indexValue l u μ = 0 ↔ Decay l μ := by
  rw [step_iff s]
  constructor
  · intro q x
    by_contra! e
    have h : 0 < excess l μ x := sub_pos.mpr e
    obtain ⟨w,d⟩ := rational_witness s h
    obtain ⟨j,rfl⟩ := a w
    exact q.not_gt ((ceiling_pos _).mpr ⟨j,d⟩)
  intro q
  apply le_antisymm _ (ceiling_nn _)
  refine le_of_not_gt fun b => ?_
  obtain ⟨j,e⟩ := (ceiling_pos _).mp b
  exact (q _).not_gt (sub_pos.mp e)

theorem index_pos (s : Scalar l r) (h : Survives l) {u : ℕ → Trial}
    (a : Function.Surjective u) : 0 < indexValue l u μ ↔ gap l < μ := by
  rw [← not_le (a:=μ),← threshold s h,← index_zero s a]
  exact ⟨fun e => e.ne',fun e => lt_of_le_of_ne (ceiling_nn _) (Ne.symm e)⟩

def lattice (l : ℕ) (x : StateWord) (w : Mesh 1) (j : ℕ) :=
  let P := pair (advance x j).data x.data
  (InfiniteBox.sign x.data * Torus.reading 1 l P.labels (roundedObservation w P.pos)).re

def checkAt (l : ℕ) (u : ℕ → Trial) (μ : ℝ) (w : Mesh 1) (n : ℕ) :=
  scan n fun j => testValue μ (lattice l (word (u j)) w)

variable {ι : Type*} {J : Filter ι} {N₀ : ι → ℕ} {B₀ : ι → Mesh 1}

def TracksPlane (l : ℕ) (J : Filter ι) (G : ι → Mesh 1) :=
  ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
    Tendsto (fun i => Torus.reading 1 l P.labels (roundedObservation (G i) P.pos))
      J (𝓝 (plane l P))

lemma TracksPlane.single (q : TracksPlane l J B₀) (x : StateWord) (j : ℕ) :
    Tendsto (fun i => lattice l x (B₀ i) j) J (𝓝 (response l x j)) := by
  have d := q _ (pair_inj (advance x j).upper x.upper)
  exact (Complex.continuous_re.tendsto _).comp (d.const_mul (InfiniteBox.sign x.data))

theorem TracksPlane.scan (q : TracksPlane l J B₀) (v : Tendsto N₀ J atTop)
    (u : ℕ → Trial) (μ : ℝ) :
    Tendsto (fun i => checkAt l u μ (B₀ i) (N₀ i)) J (𝓝 (indexValue l u μ)) :=
  scan_limit (a:=fun i j => testValue μ (lattice l (word (u j)) (B₀ i))) v
    (fun j => testValue_limit (b:=fun i => lattice l (word (u j)) (B₀ i)) μ (q.single _))

#print axioms index_zero
#print axioms index_pos
#print axioms TracksPlane.single
#print axioms TracksPlane.scan

end YMCS.Marked.InfiniteBox.Mass
