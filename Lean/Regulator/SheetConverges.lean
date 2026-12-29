import SheetQuiet
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

/-- Uniform in *all* depths at large stopping scale. -/
def UniformRead (H : ℝ → ℕ → ℝ) (z : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ F : ℝ in atTop, ∀ n : ℕ, |H F n - z| ≤ ε

lemma UniformRead.quiet {H : ℝ → ℕ → ℝ} {z : ℝ} (e : UniformRead H z) (l : ℕ+) :
    Quiets l H := by
  intro ε w C
  obtain ⟨B,v⟩ := eventually_atTop.mp (e (ε/2) (half_pos w))
  refine ⟨max B C,le_max_right _ _,0,?_⟩
  intro F n G q h j
  have i := abs_le.mp (v F ((le_max_left _ _).trans h.1) n)
  have k := abs_le.mp (v G ((le_max_left _ _).trans j.1) q)
  rw [abs_le]
  constructor <;> linarith

lemma uniform_criterion {H : ℝ → ℕ → ℝ} {z : ℝ}
    (e : ∀ S : ℕ → ℝ, (∀ i, 0 < S i) → Tendsto S atTop atTop →
      ∀ N : ℕ → ℕ, ∃ φ : ℕ → ℕ, Tendsto (fun j => H (S (φ j)) (N (φ j))) atTop (𝓝 z)) :
    UniformRead H z := by
  intro ε w
  by_contra bad
  obtain ⟨S,v,b⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp bad).and_eventually (eventually_gt_atTop (0:ℝ)))
  choose N h using fun i => not_forall.mp (b i).1
  obtain ⟨φ,r⟩ := e S (fun i => (b i).2) v N
  obtain ⟨j,m⟩ := (Metric.tendsto_nhds.mp r ε w).exists
  rw [Real.dist_eq] at m
  exact h (φ j) m.le

end
end YMCS.Torus.ObservationGrid
