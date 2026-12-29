import OffsetSharp

/-!
# A growing trial search on a common sequence of signed meshes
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

def sample (l : ℕ) (u : Period) (x : StateWord) (w : Mesh 1) (n : ℕ) :=
  (bareEntry l (advance x n) (advance x n) w -
    bareEntry l (advance (travel x u) n) (advance x n) w).re

def excess (μ : ℝ) (f : ℕ → ℝ) := f 1 - exp (-μ)^2 * f 0

def index (l : ℕ) (u : Period) (W : ℕ → Trial) (μ : ℝ) :=
  ceilingOf (fun j => excess μ (read l u (word (W j))))

def checkAt (l : ℕ) (u : Period) (W : ℕ → Trial) (μ : ℝ) (w : Mesh 1) (n : ℕ) :=
  Mass.scan n fun j => excess μ (sample l u (word (W j)) w)

variable {Q : ℕ → Trial} {N₀ : ι → ℕ}

lemma index_zero (a : Function.Surjective Q) : index l u Q μ = 0 ↔ Pass l u μ := by
  constructor
  · intro q w
    obtain ⟨j,rfl⟩ := a w
    exact le_of_not_gt fun e => q.not_gt ((ceiling_pos _).mpr ⟨j,sub_pos.mpr e⟩)
  intro q
  apply le_antisymm _ (ceiling_nn _)
  refine le_of_not_gt fun b => ?_
  obtain ⟨j,e⟩ := (ceiling_pos _).mp b
  exact (q (Q j)).not_gt (sub_pos.mp e)

lemma sample_limit (q : TracksPlane l J B₀) (u : Period) (x : StateWord) (n : ℕ) :
    Tendsto (fun i => sample l u x (B₀ i) n) J (𝓝 (read l u x n)) := by
  have t (y z : StateWord) :
      Tendsto (fun i => bareEntry l y z (B₀ i)) J (𝓝 (kernel l y z)) :=
    (q _ (pair_inj y.upper z.upper)).const_mul (InfiniteBox.sign z.data)
  exact (Complex.continuous_re.tendsto _).comp
    ((t (advance x n) (advance x n)).sub (t (advance (travel x u) n) (advance x n)))

theorem simultaneous (q : TracksPlane l J B₀) (v : Tendsto N₀ J atTop)
    (s : Scalar l r) (b : Survives l) (a : 0 < ‖flat u‖) (e : Function.Surjective Q)
    (p : 0 < μ) :
    ∃ z : ℝ, Tendsto (fun i => checkAt l u Q μ (B₀ i) (N₀ i)) J (𝓝 z) ∧
      (z = 0 ↔ μ ≤ Mass.gap l) ∧ (0 < z ↔ Mass.gap l < μ) := by
  have t := (index_zero e).trans (sharp s b a p)
  refine ⟨_,?_,t,?_⟩
  · refine scan_limit (a:=fun i j => excess μ (sample l u (word (Q j)) (B₀ i))) v ?_
    intro j
    have d := sample_limit q u (word (Q j))
    exact (d 1).sub ((d 0).const_mul _)
  rw [← not_le (a:=μ),← t]
  exact ⟨fun f => f.ne',fun f => lt_of_le_of_ne (ceiling_nn _) (Ne.symm f)⟩

#print axioms index_zero
#print axioms sample_limit
#print axioms simultaneous

end YMCS.Marked.InfiniteBox.Inertia.Offset
