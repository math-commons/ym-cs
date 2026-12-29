import InertiaCopies

/-!
# Finite stationary multiplicity or unbounded positive index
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

def OneRow (l m : ℕ) (μ : ℝ) :=
  ∃ (w : Trial) (n : ℕ), Test l μ (row m (word w) n)

lemma OneRow.witness (s : Scalar l r) (e : OneRow l m μ) : Witness l m μ := by
  obtain ⟨w,n,b⟩ := e
  exact b.rational s

lemma Rows.one (e : Rows l μ) (m : ℕ) : OneRow l m μ := by
  obtain ⟨w,h⟩ := e
  exact ⟨w,(h m).exists⟩

variable [CompleteSpace E]

theorem dichotomy (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    Witness l m μ ↔ m ≤ Module.finrank ℂ (fixedSpace A) ∨ ¬ Gap A μ := by
  by_cases h : Gap A μ
  · rw [count_iff s g v h,or_iff_left (not_not.mpr h)]
  exact iff_of_true ((all_rows s g v h).every s m) (Or.inr h)

theorem index_bound (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ)
    (p : Module.finrank ℂ (fixedSpace A) < m) :
    Witness l m μ ↔ ¬ Gap A μ := by
  rw [dichotomy s g v,or_iff_right (not_le.mpr p)]

theorem one_row_iff (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ)
    (p : Module.finrank ℂ (fixedSpace A) < m) :
    OneRow l m μ ↔ ¬ Gap A μ :=
  ⟨fun e => (index_bound s g v p).mp (e.witness s),
    fun e => (all_rows s g v e).one m⟩

theorem bounded_iff (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    (∃ m, ¬ Witness l m μ) ↔ Gap A μ := by
  refine ⟨fun ⟨m,a⟩ => by_contra fun p => a ((all_rows s g v p).every s m),fun q => ?_⟩
  refine ⟨r^2+1,fun b => ?_⟩
  exact (Nat.not_succ_le_self _) ((b.upper s g q).trans (g.vacuum_dimension s).2.2)

theorem rows_iff (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    Rows l μ ↔ ¬ Gap A μ := by
  rw [← bounded_iff s g v]
  exact ⟨fun e ⟨m,b⟩ => b (e.every s m),fun h => all_rows s g v (mt (bounded_iff s g v).mpr h)⟩

theorem mass_test (s : Scalar l r) (h : Survives l) (v : 0 < μ) :
    OneRow l (r^2+1) μ ↔ Mass.gap l < μ := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [one_row_iff s g v (Nat.lt_succ_of_le (g.vacuum_dimension s).2.2),g.gap μ v,
    threshold s h,not_le]

#print axioms OneRow.witness
#print axioms Rows.one
#print axioms dichotomy
#print axioms index_bound
#print axioms one_row_iff
#print axioms bounded_iff
#print axioms rows_iff
#print axioms mass_test

end YMCS.Marked.InfiniteBox.Inertia
