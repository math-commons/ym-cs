import ExteriorFive
/-! Applications to arbitrary continuous pressure conventions and to one
cofinal raw mesh. Neither application assumes any lower multiplicity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {D d m : ℕ} {M z b s : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

open Torus.ObservationGrid
variable {g S : ℝ} {k : ℤ} {P : Period → ℝ}

theorem actual_ceiling (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R)
    (p : Small (box P R) D) (dr : D ≤ r) (hm : 0 < M)
    (e : ready r M (3440*delta (box P R))) (z : ℝ) :
    ceiling (box (slide P z) R) r M := by
  refine five_ceiling (actual_trace hg w hR z) (square_continuous w hR z) ?_ dr hm ?_
  · rw [Small,(pressure_cancel P R z).1,(pressure_cancel P R z).2]
    exact p
  rwa [(pressure_cancel P R z).1]

theorem witness_ceiling (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R) (hS : 0 < S)
    (p : Witness g k S R ε D) (e : 256*ε*((D:ℝ)+1) ≤ 1)
    (dr : D ≤ r) (hm : 0 < M) (q : ready r M (6880*ε)) (z : ℝ) :
    ceiling (box (slide P z) R) r M := by
  obtain ⟨u,a⟩ := p.small hg w hS hR e
  exact actual_ceiling hg w hR u dr hm (ready_mono q (by linarith only [a])) z

theorem five_box_rank (k : ℤ) (hg : 0 < g) (hR : 0 < R) (hS : 0 < S) :
    ∃ P, Candidate g k P ∧ TrueLimit g k P ∧ (base S R).NeBot ∧
      ∀ D r : ℕ, D ≤ r → ∀ M : ℝ, 0 < M →
      ∀ ε : ℝ, 256*ε*((D:ℝ)+1) ≤ 1 → ready r M (6880*ε) →
      Witness g k S R ε D → ∀ z : ℝ, ceiling (box (slide P z) R) r M := by
  obtain ⟨P,w,u,_⟩ := Descent.common_profile k hg
  exact ⟨P,w,u,base_live hS hR,fun _ _ dr _ hm _ e q p =>
    witness_ceiling hg w hR hS p e dr hm q⟩

end Exterior
end YMCS.Five
end
