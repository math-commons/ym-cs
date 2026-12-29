import LinkBallPrice
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

/-- One retained law, with the original normalization. -/
def SingleMoment (F : Field M → ℝ) (z t B T : ℝ) :=
    Integrable (fun U => F U / z * exp (energyWeight t B U)) (prior M) ∧
    (∫ U, F U / z * exp (energyWeight t B U) ∂prior M) ≤ exp T

theorem LinkBall.relative (e : LinkBall F B C (t+2*c^2)) (v : Wide M) (a : Prices c D)
    (h : 1 ≤ B) (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M))
    (g : ∀ k U, F (rotate k U) = F U) (u : (∫ U, F U ∂prior M) ≤ z) (y : 0 < z) :
    SingleMoment F z t B (treePrice M B C 0 D) := by
  have b : B = (√B)^2 := (sq_sqrt (zero_le_one.trans h)).symm
  have o : 1 ≤ √B := one_le_sqrt.mpr h
  have l := (e.lower v a o b p m g).trans u
  have f := e.roof.upper v a o b p m
  have k := unmatched (C := C) (d := 0) M a.price b
  have w : (∫ U, tilted F t B U ∂prior M) ≤ exp (treePrice M B C 0 D)*z := by
    refine f.2.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr k) (p 1)).trans ?_)
    rw [exp_add,← mul_assoc,mul_comm _ z]
    exact mul_le_mul_of_nonneg_right l (exp_pos _).le
  unfold SingleMoment
  simp_rw [div_mul_eq_mul_div,← show ∀ U, tilted F t B U = F U * exp (energyWeight t B U)
    from fun _ => rfl]
  rw [integral_div,div_le_iff₀ y]
  exact ⟨f.1.div_const _,w⟩

structure BothMoments (W : Laws N) (Y : Laws M) (t B T : ℝ) : Prop where
  empty : SingleMoment Y.e W.zE t B T
  pair : SingleMoment Y.p W.zP t B T

/-- (M1) implies (M2) simultaneously for the original denominators.
No positive survival estimate is used in this direction. -/
theorem link_moments (a : Prices c D) (h : 1 ≤ B) (wide : Wide M)
    (u : LinkBall Y.e B C (t+2*c^2)) (v : LinkBall Y.p B C (t+2*c^2))
    (q : Physical W X Y) (reg : W.Regular) (g : W.good) (w : W.positive) :
    BothMoments W Y t B (treePrice M B C 0 D) := by
  have e := q.regular reg
  have y := (q.run.pairs g).1
  have m := q.run.subprobability g
  exact ⟨u.relative wide a h (fun V => (y V).left) Y.ie
    (fun k U => Complex.ofReal_injective (e.e.inv k U)) m.1 w.1,
    v.relative wide a h (fun V => (y V).right) Y.ip
    (fun k U => Complex.ofReal_injective (e.p.inv k U)) m.2 w.2⟩

theorem BothMoments.mixture (h : BothMoments W Y t B T) :
    Tilt W Y T (energyWeight t B) := by
  have e (V : Field M) : W.mixture Y V * exp (energyWeight t B V) =
      (Y.e V/W.zE * exp (energyWeight t B V) + Y.p V/W.zP * exp (energyWeight t B V))/2 := by
    unfold Laws.mixture
    ring
  constructor
  · simp_rw [e]
    exact (h.empty.1.add h.pair.1).div_const _
  · simp_rw [e]
    rw [integral_div,integral_add h.empty.1 h.pair.1]
    linarith only [h.empty.2,h.pair.2]

theorem BothMoments.away (h : BothMoments W Y t B T) (w : W.positive) (g : Y.good)
    (p : 0 ≤ t*B) (j : Away f S) : f.rare W Y (t*B*S-T) := by
  rw [Test.rare,neg_sub]
  exact ⟨j.tail (fun U => (g U).left) Y.ie w.1 p h.empty,
    j.tail (fun U => (g U).right) Y.ip w.2 p h.pair⟩

end
end YMCS.Torus.Vacuum.Forest
