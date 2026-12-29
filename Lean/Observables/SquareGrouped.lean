import SquareClasses

/-!
# A single conditional decomposition supplies the two thermal tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open Matrix Strip.Cutoff Integrated
open scoped ComplexOrder MatrixOrder
variable {I ι ζ : Type} [Fintype I] [Fintype ι] [Fintype ζ] [DecidableEq I]
  {A B Q : Matrix I I ℂ} {F U : FieldM ι I} {M : FieldM ζ I}
  {p : ι → ℝ} {a v : ζ → ℝ} {q : ζ → ι → ℝ} {d : ℕ} {δ : ℝ}

/-- The same conditional means are used for the local estimates and the readouts. -/
def Grouped (A : Matrix I I ℂ) (d : ℕ) (δ : ℝ) :=
  ∃ (ι ζ : Type) (_ : Fintype ι) (_ : Fintype ζ) (U : FieldM ι I) (a : ζ → ℝ)
      (q : ζ → ι → ℝ) (v : ζ → ℝ) (e : ζ → ζ → ℝ),
    PositiveCuts U ∧ (∑ x, U x) = A ∧ Fintype.card ζ ≤ d ∧ Split (probability U) a q ∧
    (∀ z, Estimate (q z) (posterior U) (v z)) ∧
    softness (probability U) (posterior U) + ∑ z, a z * v z ≤ δ ∧
    Readouts (retain q (posterior U)) e ∧ d * collisions a e ≤ 1+δ

theorem Grouped.balance (b : Grouped A d δ) : Balance A d δ := by
  obtain ⟨ι,ζ,_,_,U,a,s,v,e,h,rfl,j,k,c,x,l,t⟩ := b
  refine ⟨⟨ι,_,U,h,rfl,Or.inl ⟨ζ,_,a,s,v,j,k,c,x⟩⟩,?_⟩
  have y := l.purity (fun z => avg_psd (k.fibre z) h.states)
    (fun z => avg_mass (k.fibre z) h.unit) k.coarse
  rw [k.average,h.mean,square_normalized] at y
  exact (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)).trans t

lemma single_average (a : ζ → ℝ) (h : Law a) {e : ζ → ζ → ℝ}
    (v : ∀ z w, z ≠ w → e z w ≤ δ) (b : 0 ≤ δ) :
    collisions a e ≤ (∑ z, a z ^ 2) + 2 * δ := by
  unfold collisions
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  have s : (∑ z, a z * δ) = δ := by rw [← sum_mul,h.total,one_mul]
  refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (h.pos _)) s.le
  refine le_trans (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (h.pos _)) s.le
  split
  · exact b
  · exact v z w ‹_›

#print axioms Grouped.balance
#print axioms single_average

end YMCS.Five.Exterior.Slab.SquareSequence
