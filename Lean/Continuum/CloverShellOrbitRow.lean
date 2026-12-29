import CloverShellOrbit
/-! Reduction of the double norm of a translation sum to a single correlation row. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

lemma pair_sum (β : ℝ) (b : Continuous f) (c : Continuous h) :
    pairing β (orbitSum f) h = ∑ v, pairing β (push v f) h := by
  have t (v : Site N) : Continuous (fun U => push v f U * conj (h U)) := (push_cont v b).mul c.star
  rw [pairing,← show (fun U => ∑ v, push v f U * conj (h U)) =
      (fun U => orbitSum f U * conj (h U)) by funext U; rw [orbitSum,Finset.sum_mul],
    ← LinkRP.sum_mean β 0 _ t]
  rfl

lemma pair_invariant (β : ℝ) (b : Continuous f) (c : Continuous h) (v : Site N) :
    pairing β (push v f) (orbitSum h) = pairing β f (orbitSum h) := by
  have t : Continuous (fun U => f U * conj (orbitSum h U)) := b.mul (orbit_cont c).star
  have z := push_avg β 0 v t
  unfold push at z
  simpa only [pairing,push,orbit_invariant] using z

lemma power_push (g : 0 ≤ β) (b : Continuous f) (v : Site N) :
    power β (push v f) = power β f := by
  apply Complex.ofReal_injective
  rw [← pairing_power g,← pairing_power g]
  exact push_avg β 0 v (f:=fun U => f U * conj (f U)) (b.mul b.star)

theorem orbit_row (β : ℝ) (b : Continuous f) :
    power β (orbitSum f) = (Fintype.card (Site N):ℝ) * ‖∑ v, pairing β (push v f) f‖ := by
  rw [← square_power,← pairing,pair_sum β b (orbit_cont b)]
  simp only [pair_invariant β b b,sum_const,card_univ,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  rw [← pair_sum β b b,← pairing_star β f (orbitSum f),RCLike.norm_conj]

end YMCS.Marked.Shell
end
