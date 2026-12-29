import FlowFluctuation
/-!
# Two plaquette insertions at arbitrary relative positions including coincidence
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

def facePair (e f : Place N) (U : Field N) : ℂ :=
  ↑(SiteCut.mark true e U) * ↑(SiteCut.mark true f U)

lemma pair_cont (e f : Place N) : Continuous (facePair e f) :=
  (Complex.continuous_ofReal.comp (mark_cont _ _)).mul
    (Complex.continuous_ofReal.comp (mark_cont _ _))

theorem pair_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (e f : Place N) :
    ‖expectation β k (facePair e f)‖ ≤ 8 * exp c ^ 2 / β^2 := by
  have z : 0 < β := by linarith
  have h (m : ℕ) (S : Finset (Place N)) :=
    Mirror.moments d p b w m ([] : List (Layer N 2)) (unitSources N) S
  by_cases q : e = f
  · subst f
    have t := h 2 {e}
    simp only [unitSources,Sources.eval,Layer.nil,prod_const_one,one_mul,prod_singleton,
      card_singleton,pow_one,Complex.ofReal_pow] at t
    have a := Real.one_le_exp_iff.mpr w.1
    refine le_trans (by simpa only [sq] using! t :
      ‖expectation β k (facePair e e)‖ ≤ exp c * ((Nat.factorial 2:ℝ) * (2/β)^2)) ?_
    norm_num [Nat.factorial]
    field_simp
    nlinarith
  have t := h 1 {e,f}
  simp only [unitSources,Sources.eval,Layer.nil,prod_const_one,one_mul,prod_insert
    (show e ∉ ({f}:Finset _) from by simpa using q),prod_singleton,card_pair q,pow_one,
    Complex.ofReal_mul] at t
  unfold facePair
  refine t.trans ?_
  norm_num
  field_simp
  nlinarith [sq_nonneg (exp c)]

lemma double_sum (N : Shape) (β : ℝ) (k : ℤ) : second N k β =
    (∑ e : Place N, ∑ f : Place N, expectation β k (facePair e f)).re := by
  have q (U : Field N) : (Torus.energy U:ℂ)^2 = ∑ e, ∑ f, facePair e f U := by
    rw [← sum_mark,Complex.ofReal_sum,sq,Finset.sum_mul]
    exact sum_congr rfl fun e _ => Finset.mul_sum _ _ _
  have h := Stencil.mean_sum (N:=N) (fun e U => ∑ f, facePair e f U)
    (fun e => continuous_finsetSum _ fun f _ => pair_cont _ _) β k
  simp_rw [Stencil.mean_sum _ (pair_cont _) β k] at h
  unfold second
  simp_rw [q]
  exact congrArg Complex.re h

#print axioms pair_bound
#print axioms double_sum

end YMCS.Marked.FiniteLevel.Flow
