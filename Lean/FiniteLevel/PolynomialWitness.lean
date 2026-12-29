import SeamBulk
/-!
# The remaining Wilson statement can be posed at one finite polynomial degree
Only the ordinary zero shift needs identification with the existing lattice
integral. It already has the required limit and positive logarithm argument.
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
open Torus.Bridge.Chart Torus.ObservationGrid

def Packet (β : ℝ) (l L n : ℕ) :=
  ∃ (W : Shifts) (a : Sectors), Realizes W a ∧ Exact W ∧
    ∀ t x y, 0 < t → 0 < x → 0 < y → Even x →
      (W t x y 0).re = signedSum β l n (dim (t*L) (x*L) (y*L))

variable {B : Schedule} {l j t x y r : ℕ}

lemma zero_shift (B : Schedule) (l j : ℕ) (p : 0 < t) (q : 0 < x) (v : 0 < y) :
    Tendsto (fun n => factor (bulk (B.logs l j)) t x y *
        signedSum (beta 1 (B.spacing j)) l n
          (dim (t*B.count j) (x*B.count j) (y*B.count j)))
      atTop (𝓝 (primed (B.logs l j) (t,x,y))) := by
  have a : 0 ≤ beta 1 (B.spacing j) := by
    have d := B.spacing_pos j
    unfold beta
    positivity
  have b := signed_limit a (l:ℤ) (dim (t*B.count j) (x*B.count j) (y*B.count j))
  rw [primed,B.log_eq l j p,Schedule.panelLog,B.side_exact _ q,B.side_exact _ v,
    Stress.leafLog,sub_eq_add_neg,add_comm,exp_add,exp_log (strict_trace _ a _).2]
  exact b.const_mul _

theorem packet_cuts (w : ∀ n, Packet (beta 1 (B.spacing j)) l (B.count j) n)
    (r : ℕ) : B.Identities l j r := by
  choose W A b g z using w
  let P := bulk (B.logs l j)
  apply finite_criterion (W:=fun n => remove P (W n))
    (fun n => (b n).remove_bulk _) (fun n => (g n).remove_bulk _)
  intro t x y p q v e
  exact (zero_shift B l j p q v).congr (fun n => by
    simp only [remove,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      z n _ _ _ p q v e,P])

theorem frequent_packets
    (a : ∃ᶠ j in atTop, (∀ n, Packet (beta 1 (B.spacing j)) l (B.count j) n) ∧
      Fit (B.logs l j) r) : B.FiveTest l r :=
  a.mono fun _ e => ⟨packet_cuts e.1 r,e.2⟩

end Momentum

#print axioms Momentum.zero_shift
#print axioms Momentum.packet_cuts
#print axioms Momentum.frequent_packets

end FiveBox
end YMCS.Marked.FiniteLevel
