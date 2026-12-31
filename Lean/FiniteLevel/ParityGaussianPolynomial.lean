import SchurStaged
import JetOddResponse
/-!
# Real polynomial observables of the reconstructed Gaussian

The class includes finite sums of products of continuous linear forms.
It is closed under disintegration along a linear low and high split.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

inductive Poly : (E → ℝ) → Prop where
  | const (c : ℝ) : Poly (fun _ => c)
  | lin (L : E →L[ℝ] ℝ) : Poly L
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)

namespace Poly
variable {f g : E → ℝ}

lemma sub (a : Poly f) (b : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((const (-1)).mul b)

lemma sum {ι : Type} (s : Finset ι) (u : ι → E → ℝ) (h : ∀ i ∈ s, Poly (u i)) :
    Poly (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (E:=E) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem continuous (h : Poly f) : Continuous f := by
  induction h with
  | const => exact continuous_const
  | lin L => exact L.continuous
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem pull (h : Poly f) (L : F →L[ℝ] E) : Poly (fun x => f (L x)) := by
  induction h with
  | const => exact const _
  | lin T => exact lin (T.comp L)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [IsGaussian μ]

theorem moments (h : Poly f) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp f p μ := by
  induction h generalizing p with
  | const => exact memLp_const _
  | lin L =>
    exact (IsGaussian.memLp_id μ p hp).of_le_mul (c:=‖L‖) L.continuous.aestronglyMeasurable
      (ae_of_all _ L.le_opNorm)
  | add _ _ a b => exact (a p hp).add (b p hp)
  | mul _ _ a b =>
    have w : p*2 ≠ ∞ := ENNReal.mul_ne_top hp (by simp)
    letI : ENNReal.HolderTriple (p*2) (p*2) p := by
      constructor
      rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl hp),← mul_add,ENNReal.inv_two_add_inv_two,
        mul_one]
    exact (b _ w).mul' (a _ w)

theorem integrable (h : Poly f) : Integrable f μ :=
  (h.moments μ 1 (by simp)).integrable le_rfl
end Poly

inductive Separated : (E → F → ℝ) → Prop where
  | atom {f : E → ℝ} {g : F → ℝ} : Poly f → Poly g → Separated (fun x y => f x * g y)
  | add {u v} : Separated u → Separated v → Separated (fun x y => u x y + v x y)

namespace Separated
variable {u v : E → F → ℝ}

lemma mul (a : Separated u) (b : Separated v) :
    Separated (fun x y => u x y * v x y) := by
  induction a with
  | atom f g =>
    induction b with
    | atom h k =>
      refine Eq.mp (congrArg Separated ?_) (atom (f.mul h) (g.mul k))
      funext x y
      exact mul_mul_mul_comm _ _ _ _
    | add _ _ i j =>
      simp only [mul_add]
      exact i.add j
  | add _ _ i j =>
    simp only [add_mul]
    exact i.add j

lemma right (a : Separated u) (x : E) : Poly (u x) := by
  induction a with
  | atom _ g => exact (Poly.const _).mul g
  | add _ _ i j => exact i.add j

theorem average [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (μ : Measure F) [IsGaussian μ] (a : Separated u) :
    Poly (fun x => ∫ y, u x y ∂μ) := by
  induction a with
  | atom f _ =>
    simp only [integral_const_mul]
    exact f.mul (Poly.const _)
  | add i j a b =>
    simp only [integral_add ((i.right _).integrable μ) ((j.right _).integrable μ)]
    exact a.add b
end Separated

theorem Poly.split {f : G → ℝ} (a : Poly f) (L : E →L[ℝ] G) (H : F →L[ℝ] G) :
    Separated (fun x y => f (L x + H y)) := by
  induction a with
  | const c => simpa using
      (Separated.atom (Poly.const (E:=E) c) (Poly.const (E:=F) 1))
  | lin T =>
    simp only [map_add]
    simpa using (Separated.atom (Poly.lin (T.comp L)) (Poly.const (E:=F) 1)).add
      (Separated.atom (Poly.const (E:=E) 1) (Poly.lin (T.comp H)))
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

#print axioms Poly.integrable
#print axioms Separated.average
#print axioms Poly.split
end YMCS.Curvature.Block.Matching
end
