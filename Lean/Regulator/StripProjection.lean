import StripAdjoint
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
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

namespace Coupling
variable {E G : Type} [Fintype E] [Fintype G]

def weight (s : ℝ) (Z : E → SU) := ∏ i, factor s (Z i) / normal s
def expect (s : ℝ) (f : (E → SU) → ℝ) := ∫ Z, weight s Z * f Z ∂law E

lemma unit (s : ℝ) : (∫ Z : E → SU, weight s Z ∂law E) = 1 := by
  unfold law weight
  rw [integral_fintype_prod_eq_pow (fun x => factor s x / normal s),
    integral_div,← normal,div_self (normal_pos s).ne',one_pow]

lemma rename (s : ℝ) (f : (E → SU) → ℝ) (e : E ≃ G) :
    expect s (fun Z : G → SU => f (Z ∘ e)) = expect s f := by
  have t := measurePreserving_piCongrLeft (α := fun _ : G => SU) (fun _ => haar) e
  unfold expect law
  rw [← t.integral_comp' (fun Z => weight s Z * f (Z ∘ e))]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  let g := MeasurableEquiv.piCongrLeft (fun _ => SU) e Z
  have h : g ∘ e = Z := funext fun i =>
    Equiv.piCongrLeft_apply_apply (fun _ => SU) e Z i
  change weight s g * f (g ∘ e) = _
  have b : weight s g = weight s Z := by
    unfold weight
    rw [← e.prod_comp (fun i => factor s (g i) / normal s)]
    exact prod_congr rfl fun i _ => by rw [show g (e i) = Z i from congrFun h i]
  rw [b,h]

lemma discard (s : ℝ) (p : G → Prop) [DecidablePred p] (f : (Subtype p → SU) → ℝ) :
    expect s (fun Z : G → SU => f (Z ∘ Subtype.val)) = expect s f := by
  have t := measurePreserving_piEquivPiSubtypeProd (α := fun _ : G => SU) (fun _ => haar) p
  have a := t.integral_comp' (fun z => weight s z.1 * f z.1 * weight s z.2)
  rw [integral_prod_mul (fun Z => weight s Z * f Z) (weight s)] at a
  erw [unit (E := {i // ¬p i}) s,mul_one] at a
  refine Eq.trans ?_ a
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  have b := Fintype.prod_subtype_mul_prod_subtype p (fun i => factor s (Z i) / normal s)
  change weight s Z * _ =
    weight s (fun i : Subtype p => Z i) * f _ * weight s (fun i : {i // ¬p i} => Z i)
  unfold weight
  rw [mul_right_comm _ (f _),b]
  rfl

theorem project (s : ℝ) (f : (E → SU) → ℝ) (a : E → G) (h : Function.Injective a) :
    expect s (fun Z : G → SU => f (Z ∘ a)) = expect s f := by
  let e := Equiv.ofInjective a h
  exact (discard s (fun x => x ∈ Set.range a) (fun W => f (W ∘ e))).trans (@rename E {x // x ∈ Set.range a} _ (Subtype.fintype _) s f e)

end Coupling

end
end YMCS.Torus.Vacuum.Forest
