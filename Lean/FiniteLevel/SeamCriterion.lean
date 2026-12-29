import SeamWeights
import FiniteWitness
/-!
# Recover both Wilson cut tests from scalar seam values
The same tags serve every time power, the half twist and all rational projections.
No eigenspace basis or specified compact transfer is required.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Projection
variable {B : Schedule} {l j x y Q n r : ℕ} {A : Sectors} {W : Shifts}
    {U : Modes}

theorem Labels.spectrum (v : Labels B l j A U) (h : Resolution (B.logs l j) W A)
    (g : Geometry W) (d : Q ∣ 2^n) (e : Even Q) (b : 2 ≤ y) :
    Nonempty (B.Spectrum l j U Q y) := by
  have w : 0 < Q := Nat.pos_of_dvd_of_pos d (by positivity)
  have s : 0 < y := by omega
  have f : Q*1 ∣ 2^n := by simpa using d
  refine ⟨canonical f,extend (A Q y) 1,v.nn one_pos w s e,
    h.extend_sum one_pos w s e,v.odd w s e,?_⟩
  intro c M k p q m _ z
  have a : 0 < M*2^k := by positivity
  have u := m.mul_right (2^k)
  have o : M*2^k ∣ 2^n := dvd_trans ⟨c,by rw [mul_comm, z]⟩ d
  have compatible (i : ℤ) : (canonical f).χ (c*i) = (canonical o).χ i := by
    simp only [canonical,Nat.mul_one,← z,scale p]
  have read (i : ℕ) (b₁ : Odd i) (b₂ : i < M*2^k) :
      Projection.trace (canonical f) (extend (A Q y) 1) (c*(i:ℤ)) =
        Projection.trace (canonical o) (extend (A (M*2^k) y) c) ((canonical o).inv i) := by
    rw [h.trace one_pos w s e f (Nat.mul_one _),h.trace p a s u o rfl]
    have j₁ := g.recut c _ y i p a u b b₁ b₂ _ (invert o b₁)
    rw [z] at j₁
    exact j₁
  exact ⟨⟨canonical o,extend (A (M*2^k) y) c,v.nn p a s u,compatible,read⟩,
    h.extend_sum p a s u⟩

theorem Resolution.identities (h : Resolution (B.logs l j) W A)
    (g : Geometry W) (r : ℕ) : B.Identities l j r := by
  obtain ⟨U,v⟩ := h.labels
  obtain ⟨n,p,q,a⟩ := find_width r
  refine ⟨U,(v.tilted h g).cuts,n,p,q,a,fun y b _ => v.spectrum h g
    (n:=n+n) (by rw [pow_add]) ?_ b⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [e,pow_succ']
  exact (even_two_mul _).mul_right _

end Momentum

#print axioms Momentum.Labels.spectrum
#print axioms Momentum.Resolution.identities

end FiveBox
end YMCS.Marked.FiniteLevel
