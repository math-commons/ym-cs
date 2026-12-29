import SequenceGrid
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

/-- The same subtraction and the same selected sequence will be used
for every shape and every reference length. -/
def Ready (l : ℕ+) (a : ℕ → ℝ) (g : ℝ) (k : ℤ) (u : ℕ → ℝ) (n : ℕ → ℕ) (B : ℝ)
    (w : ℕ → ℝ) :=
  Calendar l a g u n B ∧ ShortTrace.Testing l n (ShortTrace.adjusted
    (fun i => beta g (a i)) k w) atTop

theorem calibrated (hl : 9 ≤ l.val) (r : Recipe l τ k) (q : 0 < g)
    (v : Tendsto a atTop (𝓝[>] 0)) (t : ∀ i, 0 < a i) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → ℝ) (n : ℕ → ℕ) (B : ℝ) (w : ℕ → ℝ),
      StrictMono φ ∧ Ready l (a ∘ φ) g k u n B w := by
  obtain ⟨ψ,u,n,B,h,c⟩ := calendar (by omega : 2 ≤ l.val) q v t
  obtain ⟨φ,y,z⟩ := r.charges.extract (by omega) c.1 c.2.1 c.2.2.1
  obtain ⟨j,f⟩ := r.charges.reference (by omega) c.1
  have e := c.comp y
  have m := r.charges.rectangles hl e.2.1 e.1 e.2.2.1 z f
  refine ⟨ψ ∘ φ,_,_,_,actualAt l (u ∘ φ) k (n ∘ φ) j (doubled 1),h.comp y,e,?_⟩
  have b : (fun i => beta g ((a ∘ ψ ∘ φ) i)) = initial l (u ∘ φ) (n ∘ φ) :=
    funext (fun i => e.2.2.2 i)
  rw [b]
  exact m

end
end YMCS.Torus.ObservationGrid
