import MeshDeficit
/-!
# Three residuals from one nonnegative sum and two multiplicity differences
The coefficients are exact identities for cyclic log traces.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace ConvexMesh
def diff₁ (F : Logs) := logCount F 1 1 - logCount F 1 2
def diff₂ (F : Logs) := logCount F 1 2 - logCount F 2 2

variable {F : Logs} {r : ℕ}

theorem rows (c : CyclicLogs F) :
    7 * errorAt F triple = 7*lineBend F 1 1 - 6*diff₁ F - 2*diff₂ F ∧
    7 * errorAt F sheet = 7*lineBend F 1 3 - 7*lineBend F 1 1 +
      14*lineBend F 2 1 + 4*diff₁ F - 8*diff₂ F ∧
    7 * errorAt F cube = 7*deficit F - 21*lineBend F 1 3 -
      42*lineBend F 2 1 + 6*diff₁ F + 30*diff₂ F := by
  obtain ⟨a,b,d⟩ := residual_rows F
  rw [a,b,d]
  unfold diff₁ diff₂ logCount lineBend deficit little triple sheet cube big
  simp only [c 2 1 1 (by decide) (by decide) (by decide),
    c 1 2 1 (by decide) (by decide) (by decide),
    c 2 1 2 (by decide) (by decide) (by decide),
    c 2 2 1 (by decide) (by decide) (by decide),
    c 3 1 1 (by decide) (by decide) (by decide),
    c 1 3 1 (by decide) (by decide) (by decide),
    c 3 1 3 (by decide) (by decide) (by decide),
    c 3 3 1 (by decide) (by decide) (by decide),
    c 2 1 3 (by decide) (by decide) (by decide),
    c 3 2 1 (by decide) (by decide) (by decide)]
  exact ⟨by ring,by ring,by ring⟩

theorem recover (c : CyclicLogs F)
    (n : exp (offset F) ≤ (r:ℝ)+1/8) (e : 1024*deficit F ≤ tolerance r)
    (a : 0 ≤ lineBend F 1 1 ∧ lineBend F 1 1 ≤ deficit F)
    (b : 0 ≤ lineBend F 1 3 ∧ lineBend F 1 3 ≤ deficit F)
    (w : 0 ≤ lineBend F 2 1 ∧ lineBend F 2 1 ≤ deficit F)
    (u : |diff₁ F| ≤ 100*deficit F) (v : |diff₂ F| ≤ 100*deficit F) :
    Fit F r := by
  obtain ⟨p,q,s⟩ := rows c
  apply of_cells n
  intro z h
  rw [cell_cancel]
  rcases h with rfl|rfl|rfl
  · rw [p]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp u,abs_le.mp v,a,e],
      by linarith only [abs_le.mp u,abs_le.mp v,a,e]⟩
  · rw [q]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp u,abs_le.mp v,a,b,w,e],
      by linarith only [abs_le.mp u,abs_le.mp v,a,b,w,e]⟩
  rw [s]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp u,abs_le.mp v,b,w,e],
    by linarith only [abs_le.mp u,abs_le.mp v,b,w,e]⟩
end ConvexMesh

#print axioms ConvexMesh.rows
#print axioms ConvexMesh.recover

end FiveBox
end YMCS.Marked.FiniteLevel
