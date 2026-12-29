import BellTransport
/-!
# A calibration on one box controls all physical families at the same coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

theorem Central.transfer (u : Central lmt W k b a) (e : 0 < a)
    (q : Family lmt W b L) (v : Family lmt U b H) :
    Central lmt U k b (a/3) := by
  unfold Central at u
  refine ⟨v.good.mono (fun i m => (step_pos _ m.2.pos (by positivity : 0 < a/3)).le),
    step_ratio v _,?_⟩
  intro x y
  obtain ⟨R,r,l,p⟩ := share (div_pos (amount_pos v.live) (amount_pos q.live)) y
  have h := (u.chord_limit q v R).add ((q.rate_limit v).mul_const (R^2/4))
  rw [zero_add] at h
  have c := ((q.rate_limit v).sqrt).const_mul R
  filter_upwards [h.eventually (gt_mem_nhds p),c.eventually (lt_mem_nhds l),
    v.good,u.cost R r,(shifted q u.scale R).good] with i z g j m t
  have d := compare_step (W i) (U i) j.2.pos e (le_of_lt g)
  have f := mul_pos y (step_pos (U i) j.2.pos (by positivity : 0 < a/3))
  refine (small_chord j.1 k t.2.pos.le f.le d).trans ?_
  linarith only [z,mul_le_mul_of_nonneg_left m (rate_pos (W i) (U i)).le]

lemma refine_family {l' : Filter I} (q : Family lmt W b L) (p : l' ≤ lmt) :
    Family l' W b L :=
  ⟨q.live,q.escapes.mono_left p,q.parity.filter_mono p,fun i => (q.spans i).mono_left p⟩

lemma family_resize (q : Family lmt W b L) (u : Tendsto g lmt (𝓝 x)) (p : 0 < x) :
    Family lmt W (fun i => b i*g i) (fun t => L t / x) := by
  refine ⟨fun i => div_pos (q.live i) p,q.escapes.atTop_mul_pos p u,q.parity,?_⟩
  intro t
  refine ((q.spans t).div u p.ne').congr fun i => ?_
  rw [Pi.div_apply,div_mul_eq_div_div]
  ring

lemma settled (v : Ultrafilter I) (p : ∀ᶠ i in (v:Filter I), g i ∈ Set.Icc 1 (1+w)) :
    ∃ x ∈ Set.Icc 1 (1+w), Tendsto g (v:Filter I) (𝓝 x) := by
  exact isCompact_Icc.ultrafilter_le_nhds (v.map g) (le_principal_iff.mpr p)

#print axioms Central.transfer
#print axioms refine_family
#print axioms family_resize
#print axioms settled
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
