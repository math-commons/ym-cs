import SignedFiveRoomPrice
/-! Fit linearly many cells at a common spacing on arbitrary positive rectangles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

lemma space_scale (r : ℕ) (h : L ∈ sizes) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ n ≤ blocks δ q, Space r (blocks δ q) n q.sides := by
  obtain ⟨j,_,e⟩ := exists_min_image univ L univ_nonempty
  let t := (r:ℝ)+7
  have w : 0 < t := by unfold t; positivity
  let u := L j / 2 / t
  have z := h j
  have p : 0 < u := by unfold u; positivity
  have a : ∀ᶠ q : Mesh 1 in approach thermalNode L, Space r (blocks u q) (blocks u q) q.sides := by
    refine eventually_all.mpr fun d => ?_
    have y : u*t < L d := by
      rw [show u*t = L j/2 by unfold u; exact div_mul_cancel₀ _ w.ne']
      exact (half_lt_self z).trans_le (e _ (mem_univ _))
    have b := (physicalArm h d).reaches.sub
      (((block_length (r:=id) (spacing L) p).mul_const t).add (spacing L))
    rw [add_zero] at b
    filter_upwards [b.eventually (lt_mem_nhds (sub_pos.mpr y))] with q v
    have l := (sub_pos.mp v).le
    change q.a * (blocks u q:ℝ)*t + q.a ≤ q.a * (q.sides d).val at l
    have g : ((blocks u q*(r+1)+(1+6*blocks u q):ℕ):ℝ) ≤ (q.sides d).val := by
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) l) q.pos
      unfold t
      push_cast
      ring
    unfold RoomFor
    exact_mod_cast g
  exact ⟨u,p,a.mono fun _ g n l d => (g d).fewer l⟩

lemma share_small (h : 0 ≤ C) (p : 0 < δ) (q : Mesh 1) :
    share (blocks δ q) C ≤ C/δ*q.a := by
  have y := blocks_pos δ q
  rw [share,div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ p,mul_assoc]
  exact mul_le_mul_of_nonneg_left (blocks_room q δ) h

end YMCS.Marked.Shell.LocalPhase
end
