import CircuitScales

/-!
# A growing gap suppresses the discarded modes at any rate of growth
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
open Torus Torus.ShortTrace Torus.ObservationGrid
open Torus.Bridge Chart
open Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts
open Five.Exterior.Counts.Crossover (Scale count)
open InfiniteBox.Discrete (number)
open Clover (Domain bulkWeight)
open Freeze (With Supported)
open Stress (bareList bare_valid unitWeight)
variable {l d p k n m : ℕ} {σ B : ℝ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι} {G : ι → Mesh 1}
variable {L U T X Y J K R S D M : ι → ℕ}
variable {F₀ G₀ : ι → Chart.Input → ℂ}

lemma Setting.tail (a : Setting V G L l d σ)
    (x : lengthens (↑V) G X) (y : lengthens (↑V) G Y) (u : lengthens (↑V) G R) :
    Tail V l d (coupling G) X Y R := by
  obtain ⟨H,z⟩ := a.domain.holds.exists
  obtain ⟨δ,w,g⟩ := z.fine
  have t := tendsto_exp_neg_atTop_nhds_zero.comp
    ((show Tendsto (fun i => (G i).a*(R i:ℝ)) (↑V) atTop from u).const_mul_atTop a.domain.rate)
  unfold lengthens at x y
  refine ⟨.of_forall (fun _ => (coupling_pos ..).le),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_⟩
  · filter_upwards with i
    have p := bare_valid (l:ℤ) (X i) (Y i) (coupling_pos G i).le
    exact pow_nonneg (div_nonneg (p.1 d) p.top.le) _
  filter_upwards [a.fine.eventually (gt_mem_nhds w),x.eventually (eventually_ge_atTop (2*H)),
    y.eventually (eventually_ge_atTop (2*H))] with i e b c
  obtain ⟨h,f⟩ := g (G i) e
  have p := bare_valid (l:ℤ) (X i) (Y i) (coupling_pos G i).le
  have j := h.gap (x:=X i) (y:=Y i)
    (Nat.cast_le.mp ((mul_le_mul_iff_right₀ (G i).pos).mp (f.trans b)))
    (Nat.cast_le.mp ((mul_le_mul_iff_right₀ (G i).pos).mp (f.trans c))) (j:=d) le_rfl
  refine (pow_le_pow_left₀ (div_nonneg (p.1 d) p.top.le) j (R i)).trans_eq ?_
  rw [← exp_nat_mul]
  simp only [Function.comp_apply]
  congr 1
  ring

lemma lengthens.drop (a : lengthens φ G D)
    (b : ∃ H : ℝ, ∀ᶠ i in φ, (G i).a * (R i:ℝ) ≤ H)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    lengthens φ G (gap R D) := by
  obtain ⟨H,h⟩ := b
  unfold lengthens at a ⊢
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h,v.eventually (gt_mem_nhds zero_lt_one),
    a.eventually (eventually_ge_atTop (K+H+1))] with i e g y
  have z : (D i:ℝ) ≤ (gap R D i:ℝ) + R i + 1 := by
    exact_mod_cast (show D i ≤ gap R D i + R i + 1 by unfold gap;omega)
  linarith only [mul_le_mul_of_nonneg_left z (G i).pos.le,e,g,y]

lemma lengthens.above (a : lengthens φ G D)
    (b : ∃ H : ℝ, ∀ᶠ i in φ, (G i).a * (R i:ℝ) ≤ H) :
    ∀ᶠ i in φ, R i < D i := by
  obtain ⟨H,h⟩ := b
  unfold lengthens at a
  filter_upwards [a.eventually (eventually_gt_atTop H),h] with i u e
  exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (G i).pos).mp (e.trans_lt u))

#print axioms Setting.tail
#print axioms lengthens.drop
#print axioms lengthens.above

end YMCS.Marked.Corner.Circuit
