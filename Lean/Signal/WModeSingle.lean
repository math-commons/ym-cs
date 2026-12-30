import WModeDensity
/-! One character against an arbitrary second weight reads only its own coefficient. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma pick (χ : AddChar G ℂ) (K : G → ℂ) (y : G) :
    ∑ x, frequency χ x * K (x-y) = χ y * coefficient K χ := by
  rw [coefficient,← mul_div_assoc,mul_sum,sum_div]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro x
  change χ x / _ * K (x-y) = χ y * (χ (x-y) * K (x-y)) / _
  rw [← mul_assoc,← χ.map_add_eq_mul,add_sub_cancel,div_mul_eq_mul_div]

lemma single (χ : AddChar G ℂ) (K g : G → ℂ) :
    stencil (frequency χ) g (fun x y => K (x-y)) =
      (∑ y, χ y * conj (g y)) * coefficient K χ := by
  rw [stencil,sum_comm,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_right_comm _ (conj (g y)) (coefficient _ _),← pick,sum_mul]
  exact sum_congr rfl fun x _ => mul_right_comm _ _ _

lemma single_bound (χ : AddChar G ℂ) (K : G → ℂ) {g : G → ℂ}
    (e : (∑ x, ‖g x‖) ≤ 1) :
    ‖stencil (frequency χ) g (fun x y => K (x-y))‖ ≤ ‖coefficient K χ‖ := by
  rw [single,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul,χ.norm_apply,one_mul,RCLike.norm_conj] using e

def contrast (F : Area → ℂ) (x : Area) := F x - F (x+half)
def weights (N : Shape) (F : Area → ℂ) (x : Plane.Base N) :=
  F (chart N x) / (Fintype.card (Plane.Base N):ℂ)

def against (K g : Plane.Base N → ℂ) (F : Area → ℂ) :=
  stencil (weights N (contrast F)) g (fun x y => K (x-y))

lemma character_apply (m : Index) (x : Plane.Base N) : character N m x = wave m (chart N x) := rfl

lemma tone_pair (K g : Plane.Base N → ℂ) (m : Index) :
    against K g (wave m) = (1-wave m half) *
      stencil (frequency (character N m)) g (fun x y => K (x-y)) := by
  simp only [against,weights,contrast,stencil,wave_add,frequency,character_apply,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

#print axioms single_bound
#print axioms tone_pair

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
