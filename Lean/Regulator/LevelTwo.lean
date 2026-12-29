import LevelNeeded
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

def TwoTest (g : ℝ) (k : ℤ) (U V W : Set ℝ) :=
  ∀ t ∈ U, ∀ x ∈ V, ∀ y ∈ W,
    Settled g k (meshOf (cell t x y))

theorem covers_suffice (s : CanonicalPrices k) (p : 0 < g)
    (u : Determines U) (v : Determines V) (w : Determines W)
    (e : ∀ t ∈ U, ∀ x ∈ V, ∀ y ∈ W, ∃ A, Follows A (cell t x y) ∧ Settled g k A) :
    PartitionLimit k := by
  have a : UniquePrices g k := by
    intro f h c d
    have test : DoubleTest f h U V W := by
      intro t m x j y n
      obtain ⟨_,i,q⟩ := e t m x j y n
      exact q.defect i p (u.1 t m) (v.1 x j) (w.1 y n) c d
    exact test.global (c.traced p) (d.traced p) c.1 d.1 u v w
  obtain ⟨_,b⟩ := s.has p
  intro R g' r z
  exact (a.true_limit s p b).partition p r z

/-- Only two-sheet prices on a product of determining sets, on the
original grid and with the very same spacing on both sheets. -/
theorem two_sheet (s : CanonicalPrices k) (p : 0 < g)
    (u : Determines U) (v : Determines V) (w : Determines W) :
    PartitionLimit k ↔ TwoTest g k U V W := by
  constructor
  · intro z t m x j y n
    obtain ⟨_,b⟩ := s.has p
    have r := u.1 t m
    have i := v.1 x j
    have q := w.1 y n
    exact ⟨_,(z.unique p).thermal s p r i q (follows_mesh (cell_live r i q)) b⟩
  intro z
  apply covers_suffice s p u v w
  intro t m x j y n
  exact ⟨_,follows_mesh (cell_live (u.1 _ m) (v.1 _ j) (w.1 _ n)),z t m x j y n⟩

end
end YMCS.Torus.ObservationGrid
