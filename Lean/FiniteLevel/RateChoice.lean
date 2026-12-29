import RateEnter
/-!
# The constant loss in gap units can tend to one
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
def stretch (δ : ℝ) := 1+δ+δ^2
def fee (δ : ℝ) := 2*(1+δ)*log (stretch δ)/δ

lemma stretch_range (p : 0 < δ) (j : δ < 1) : 1 < stretch δ ∧ stretch δ ≤ 3 := by
  unfold stretch
  constructor <;> nlinarith

lemma pace (p : 0 < δ) (j : δ < 1) :
    Pace (1+δ) (1+δ) (stretch δ) (δ^2/8) (fee δ) := by
  obtain ⟨u,v⟩ := stretch_range p j
  refine ⟨by linarith,le_rfl,u.le,?_,?_⟩
  · have e := mul_le_mul_of_nonneg_right v (sq_nonneg δ)
    unfold stretch at e ⊢
    linarith only [e,sq_nonneg δ]
  unfold fee
  rw [add_sub_cancel_left,mul_div_cancel₀ _ p.ne']

lemma fee_bound (p : 0 < δ) (j : δ < 1) : fee δ*(1+δ)/2 < (1+δ)^3 := by
  have b := (stretch_range p j).1
  have h := log_lt_sub_one_of_pos (one_pos.trans b) b.ne'
  have z : log (stretch δ) < (1+δ)*δ := by unfold stretch at *; linarith
  unfold fee
  field_simp
  linarith only [z]

lemma room (p : 0 < δ) (j : δ < 1) (z : 0 < v) (k : (9*v)^δ ≤ δ^2/8)
    (e : 9*v ≤ 1) : Room (1+δ) (stretch δ) (δ^2/8) v := by
  have b : 9*v ≤ (9*v)^δ := by
    calc
      _ = (9*v)^(1:ℝ) := (rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) e j.le
  obtain ⟨g,h⟩ := stretch_range p j
  have u : stretch δ ^ 2*v ≤ 9*v :=
    mul_le_mul_of_nonneg_right (by nlinarith) z.le
  refine ⟨z.le,by nlinarith,u.trans (b.trans k),?_⟩
  rw [add_sub_cancel_left]
  exact (rpow_le_rpow (by positivity) u p.le).trans k

#print axioms pace
#print axioms fee_bound
#print axioms room
end YMCS.Marked.FiniteLevel.Rectangle.Quant
