import InverseResidue
/-!
# Both cut tests hold on every fixed-level Wilson schedule
At each polynomial degree build one family of translated complex integrals.
Compactness and spectral identification give the common odd labels at the
cutoff. No bulk estimates or decay assumptions enter these identities.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Periods
open Lattice Torus.Bridge Chart
variable {X Y T : ℕ+} {m : ℤ}

variable {L : ℕ} {β : ℝ}

theorem exact_seams (b : 0 ≤ β) (j r : ℕ) (e : 0 < L) :
    Momentum.Exact (shifted β j r L) := by
  constructor
  · intro t x y p q _
    simpa using (scaled (u:=1) (h:=1) e p q (d:=2) (by decide) (by norm_num) β j r y)
  · intro t x _ _
    exact positive b e j r t (2*x) x
  intro c d y u p q _ _ _ _ m h
  simpa only [Nat.mul_one,mul_one,Nat.cast_one,Nat.mul_comm d c,mul_comm (u:ℤ) (c:ℤ)]
    using scaled e one_pos p q h β j r y

theorem packet (b : 0 ≤ β) (j r : ℕ) (e : 2 ≤ L) : Momentum.Packet β r L j := by
  obtain ⟨A,h⟩ := sectors b j r e
  exact ⟨_,A,h,exact_seams b j r (by omega),fun t x y _ _ _ _ => zero _ _ _ _ t x y⟩

end Periods

namespace Schedule

theorem wilson_identities (B : Schedule) (l j r : ℕ) : B.Identities l j r := by
  have b : 0 ≤ beta 1 (B.spacing j) := by
    have x := B.spacing_pos j
    unfold beta
    positivity
  exact Momentum.packet_cuts (fun n => Periods.packet b n l (B.count_two j)) r

end Schedule

#print axioms Periods.exact_seams
#print axioms Periods.packet
#print axioms Schedule.wilson_identities

end FiveBox
end YMCS.Marked.FiniteLevel
