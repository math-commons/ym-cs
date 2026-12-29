import UniformCanonical
import LevelOnes
import LevelCompact

/-! Discrete spectra for the unmarked partition, and criteria involving
only signed partition ratios on actual two-sheet covers. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace YMCS.Descent
open Torus Torus.ObservationGrid Torus.ShortTrace

theorem discrete_trace {a : ℕ → ℝ} {g : ℝ} (k : ℤ) (p : 0 < g)
    (u : ∀ i, 0 < a i) (v : Tendsto a atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (f : Period → ℝ), StrictMono φ ∧ Growth f ∧
      Profile (a ∘ φ) (truePrice (a ∘ φ) g k) g k f ∧ SelectedLimit (a ∘ φ) g k f ∧
      ∀ (s x y : ℝ), 0 < x → 0 < y →
        ∃! X, HeatList (fun t => slide f s (cell t x y)) X := by
  obtain ⟨φ,f,q,m,h,l⟩ := canonical_profiles k g p a u v
  have c : Candidate g k f := ⟨m,a ∘ φ,fun _ => u _,v.comp q.tendsto_atTop,h⟩
  exact ⟨φ,f,q,m,h,l,fun s _ _ d e => ((c.traced p).slide_by s).list d e⟩

variable {U V W : Set ℝ} {R g : ℝ}

theorem sparse_iff (k : ℤ) (p : 0 < g) (q : 0 < R)
    (u : Determines U) (v : Determines V) (w : Determines W) :
    PartitionLimit k ↔ SimpleTest g k R (panels U V W) :=
  sparse (canonical_profiles k) p q u v w

theorem two_sheet_iff (k : ℤ) (p : 0 < g)
    (u : Determines U) (v : Determines V) (w : Determines W) :
    PartitionLimit k ↔ TwoTest g k U V W :=
  two_sheet (canonical_profiles k) p u v w

theorem small_sheet_iff (k : ℤ) (p : 0 < g) (q : 0 < R) :
    PartitionLimit k ↔ TwoTest g k (shortSet R) (shortSet R) (shortSet R) :=
  two_sheet_iff k p (short_ok q) (short_ok q) (short_ok q)

theorem one_cube_iff (k : ℤ) (p : 0 < g) (q : 0 < R) :
    PartitionLimit k ↔ OneCube g k R :=
  one_cube (canonical_profiles k) p q

end YMCS.Descent
