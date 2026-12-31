import JetWordLift

/-!
# The rooted row estimate in the word alphabet
For fixed d the cost is independent of the number of Gaussian triples,
of the volume and of the radius of the conditioned ball.
-/
set_option autoImplicit false
noncomputable section
open Finset Real MeasureTheory
namespace YMCS.Curvature.WordBound
open AbsoluteSeries
open Monomials Majorant OrderedExp CountWords

variable {ι α E : Type} [LinearOrder ι] [MeasurableSpace E] [Countable ι]
  [DecidableEq α] {D : Data ι α E ℂ} (T : Test D)
  {b u z : ℝ} {d : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) (eq : b*(D.s*T.u) = u)
  (hz : T.z ≤ z) (uz : 4*loss d*u ≤ z) (cz : T.C*z ≤ 1/8)

include T hd hb eq hz uz cz

theorem point (root : ι) (L : Finset (ι × Word α)) (x : E) :
    ∑ k ∈ L with root ∈ D.lists.S k, cost D b d x k ≤
    T.C*u * bell D x := by
  have nq := D.Qnn x
  have nz := T.hz.trans hz
  have nu : 0 ≤ u := eq ▸ mul_nonneg (zero_le_one.trans hb) (mul_nonneg D.pos.le T.hu)
  have z1 := (le_mul_of_one_le_left nz T.hc).trans (cz.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  exact dominate _ D.S root T.hv (zero_le_one.trans T.hc) T.rows (fun F => T.roots F root)
    (cost D b d x) (tariff u z (D.Q x))
    (fun n => by unfold tariff; positivity)
    (fun k _ hk => charge T hd hb eq hz uz z1 x k hk)
    (fun k hk bad => by
      rw [cost_eq,Majorant.cost_zero k x (mem_filter.mp hk).2 bad, mul_zero])
    (total nu nz (zero_le_one.trans T.hc) (T.unit _ ⟨x,rfl⟩) cz)

variable [Countable α] {μ : Measure (ι → E)} {ν : Measure E} [IsProbabilityMeasure ν]

theorem small (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (ib : Integrable (bell D) ν) (mb : ∫ x, bell D x ∂ν ≤ 24576)
    (budget : T.C*u ≤ 1/98304) (L : Finset (ι × Word α)) :
    (book D d hb).Small μ L 1 := by
  refine ⟨zero_le_one,le_rfl,fun _ _ => le_rfl,fun _ _ => Or.inl (by simp [book]),?_⟩
  intro root
  let F := L.filter (fun k => root ∈ D.lists.S k)
  have i (k : ι × Word α) : Integrable (fun x => cost D b d x k) ν := by
    simp_rw [cost_eq D d b _ k]
    exact (Majorant.cost_int k).const_mul _
  simp_rw [marginal D d hb marg]
  change (∑ k ∈ F, ∫ x, cost D b d x k ∂ν) ≤ _
  rw [← integral_finsetSum F (f:=fun k x => cost D b d x k) (fun k _ => i k)]
  have h := integral_mono
    (integrable_finsetSum F (f:=fun k x => cost D b d x k) (fun k _ => i k))
    (ib.const_mul (T.C*u))
    (show (fun x => ∑ k ∈ F, cost D b d x k) ≤ (fun x => T.C*u*bell D x)
      from fun x => point T hd hb eq hz uz cz root L x)
  rw [integral_const_mul] at h
  have nu : 0 ≤ u := eq ▸ mul_nonneg (zero_le_one.trans hb) (mul_nonneg D.pos.le T.hu)
  have nn := mul_nonneg (zero_le_one.trans T.hc) nu
  exact h.trans ((mul_le_mul_of_nonneg_left mb nn).trans (by linarith only [budget]))

#print axioms small
end YMCS.Curvature.WordBound
end
