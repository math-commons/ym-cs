import SheetEnough
import SheetConverges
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

lemma UniquePrices.uniform_read (z : UniquePrices 4 k) (s : CanonicalPrices k)
    (u : Candidate 4 k f) (p : 0 < R) (b : 54*R^3 ≤ r.V) (h : ShortTriple R t x y) :
    UniformRead (r.observe R t x y) (defect f t x y) := by
  apply uniform_criterion
  intro S d w N
  let a := fun j => (S j*l.val^(N j))⁻¹
  have c (j) : 0 < a j := by unfold a; have := d j; positivity
  have m : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨bare_spacing (a := a) (φ := id) (l := l) (N := N) d w (fun i => rfl),
      Eventually.of_forall c⟩
  obtain ⟨φ,g,q,o,j,_⟩ := s 4 (by norm_num) a c m
  have i := z _ _ u ⟨o,a ∘ φ,fun i => c _,m.comp q.tendsto_atTop,j⟩
  obtain ⟨v₁,v₂,v₃⟩ := h.live p
  have e : defect f t x y = defect g t x y := by
    rw [defect,defect,i (cell_live v₁ v₂ v₃),
      i (cell_live (by positivity : 0 < 2*t) v₂ v₃)]
  rw [e]
  exact ⟨φ,j.observe p h b (S := S ∘ φ) (N := N ∘ φ) (φ := id) (fun i => d _)
    (w.comp q.tendsto_atTop) (fun i => rfl)⟩

theorem Recipe.test_iff (hl : 2 ≤ l.val) (r : Recipe l τ k)
    (p : 0 < R) (b : 54*R^3 ≤ r.V) (s : CanonicalPrices k) :
    PartitionLimit k ↔ r.testSheets R := by
  constructor
  · intro e t x y h
    have q : (0:ℝ) < 4 := by norm_num
    obtain ⟨_,u⟩ := s.has q
    exact ((e.unique q).uniform_read s u p b h).quiet l
  exact fun e => e.suffices_for_limit hl p b s

end
end YMCS.Torus.ObservationGrid
