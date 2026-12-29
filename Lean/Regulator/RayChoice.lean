import RayTwo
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

structure Recipe (l : ℕ+) (τ : ℝ) (k : ℤ) where
  setup : Setup l τ k
  γ : ℝ
  D : ℝ
  D' : ℝ
  V : ℝ
  d : ℝ
  prices : ℝ → ℝ
  physical : PhysicalResult setup γ D
  charges : Charges setup γ D D' V d prices

def Recipe.test (r : Recipe l τ k) :=
  CapLimits r.setup r.γ r.D r.D' r.V r.d r.prices

lemma recipe (h : Masked p γ D) : Nonempty (Recipe l τ k) := by
  obtain ⟨f,u,w,v,e⟩ := h
  obtain ⟨H₀,s⟩ := e.charges
  exact ⟨⟨p,γ,D,u,w,v,H₀,f,s⟩⟩

theorem Recipe.sufficient {m : ℕ+} (x : Recipe l τ k) (y : Recipe m τ k)
    (hl : 9 ≤ l.val) (hm : 9 ≤ m.val) (c : Nat.Coprime l.val m.val)
    (a : x.test) (b : y.test) :
    PartitionLimit k :=
  two_blocks (by omega) (by omega) c (one_block hl x.charges a) (one_block hm y.charges b)

end
end YMCS.Torus.ObservationGrid
