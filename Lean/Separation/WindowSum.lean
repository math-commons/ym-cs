import WindowContact
/-! Bound the reflected self-pair of a time sum using the integrable contact price. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

variable {m : ℕ} {F : ι → Fin m → Field N → ℂ}
    {f : ℕ → ℝ} {B : ℝ}

def total (F : ι → Fin m → Field N → ℂ) (i : ι) (U : Field N) := ∑ x, F i x U

def entry (β : ℝ) (l : ℕ) (F : ι → Fin m → Field N → ℂ) (t : ℤ)
    (i j : ι) (x y : Fin m) :=
  XJ.innerRP β l (moveField (t-1) (F i x)) (F j y)

lemma expand (c : ∀ i x, Continuous (F i x)) (t : ℤ) (i j : ι) :
    panel β l (total F) t i j = ∑ x, ∑ y, entry β l F t i j x y := by
  let H := fun x y (U : Field N) =>
    moveField (t-1) (F i x) U * conj (F j y (LinkRP.reflectField U))
  have p (x y) : Continuous (H x y) :=
    (Mixed.translate_cont _ (c i x)).mul
      (Complex.continuous_conj.comp ((c j y).comp reflection_cont))
  change _ = ∑ x, ∑ y, expectation β l (H x y)
  simp only [fun x => LinkRP.sum_mean β l (H x) (p x)]
  rw [LinkRP.sum_mean β l _ (fun x => continuous_finsetSum _ (fun y _ => p x y))]
  refine congrArg (expectation β l) (funext fun U => ?_)
  simp only [total,moveField,H,map_sum,sum_mul,mul_sum]
  rw [sum_comm]

structure Smear (β : ℝ) (l : ℕ) (F : ι → Fin m → Field N → ℂ)
    (R : ℤ) (r : ℕ) (f : ℕ → ℝ) (B : ℝ) : Prop where
  cont : ∀ i x, Continuous (F i x)
  support : ∀ i x, Slab R (r-R-1) (F i x)
  nonneg : ∀ x, 0 ≤ f x
  cost : ∀ t : ℤ, |t| ≤ R → ∀ i x y, ‖entry β l F t i i x y‖ ≤ f (delay x y)
  bill : 2 * ∑ j ∈ range m, f j ≤ m*B

theorem Smear.enough (w : Smear β l F R r f B)
    (t : ℤ) (v : |t| ≤ R) (i : ι) : (panel β l (total F) t i i).re ≤ (m:ℝ)^2*B := by
  rw [expand w.cont]
  refine (Complex.re_le_norm _).trans ((twice f w.nonneg _ (w.cost t v i)).trans ?_)
  exact (mul_le_mul_of_nonneg_left w.bill (Nat.cast_nonneg _)).trans_eq (by ring)

theorem Smear.move [Fintype ι] (w : Smear β l F R r f B)
    (a : EvenBox N) (b : 1 ≤ β) (u : XJ.Cut N r)
    (d : 1 ≤ n) (t : (n:ℤ) * |h| ≤ R) (i j : ι) :
    (n:ℝ) * ‖panel β l (total F) h i j - panel β l (total F) 0 i j‖ ≤ 2*((m:ℝ)^2*B) := by
  apply slab_motion a b u _ _ w.enough d t
  · intro i
    exact continuous_finsetSum _ (fun x _ => w.cont i x)
  intro i U V q
  exact sum_congr rfl (fun x _ => w.support i x U V q)

#print axioms expand
#print axioms Smear.enough
#print axioms Smear.move

end YMCS.Torus.WilsonLoop.Time.Separation

