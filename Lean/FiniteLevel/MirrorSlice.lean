import MirrorTilt
/-!
# A product rule for spatial tests controlled by local exponential weights
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {c D r s : ℝ} {S T : Finset (Place N)} {z : Site N}

def Controlled (β : ℝ) (i : Axis) (P : Field N → ℂ) (S : Finset (Place N)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ L : List (Layer N i), ∀ U, P U = (r:ℂ) * (Layer.eval L U * (tilt β S U:ℂ))

lemma Controlled.product (u : Controlled β i P S r) (v : Controlled β i Q T s)
    (h : Disjoint S T) : Controlled β i (P * Q) (S ∪ T) (r*s) := by
  obtain ⟨ur,L,e⟩ := u
  obtain ⟨vs,K,g⟩ := v
  refine ⟨mul_nonneg ur vs,L++K,fun U => ?_⟩
  rw [Pi.mul_apply,e,g,Layer.append,tilt,tilt,tilt,prod_union h,Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring

lemma Controlled.spectators (u : Controlled β i P S r) (K : List (Layer N i)) :
    Controlled β i (P * Layer.eval K) S r := by
  obtain ⟨ur,L,e⟩ := u
  refine ⟨ur,L++K,fun U => ?_⟩
  rw [Pi.mul_apply,e,Layer.append]
  ring

lemma Controlled.bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (u : Controlled β i P S r) : ‖expectation β k P‖ ≤ r * exp c ^ S.card := by
  obtain ⟨ur,L,e⟩ := u
  have y : expectation β k P = (r:ℂ) *
      expectation β k (fun U => Layer.eval L U * (tilt β S U:ℂ)) := by
    unfold expectation
    rw [← mul_div_assoc,← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun U => by dsimp only; rw [e]; ring)
  rw [y,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ur]
  exact mul_le_mul_of_nonneg_left (exponential d p b w L S) ur

theorem controlled (ps : OnSlice i z P) (pc : Continuous P) (u : 0 < r)
    (a : ∀ e ∈ S, e.2 = i ∧ e.1 i = z i)
    (q : ∀ U, ‖P U‖ ≤ r * tilt β S U) : Controlled β i P S r := by
  have w (U : Field N) : 0 < r * tilt β S U := mul_pos u (tilt_pos _ _ _)
  have v (U : Field N) : ((r * tilt β S U:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (w U).ne'
  let X : Layer N i :=
    { atSite := z
      fn := fun U => P U / ((r * tilt β S U:ℝ):ℂ)
      cont := pc.div (Complex.continuous_ofReal.comp (continuous_const.mul (tilt_cont _ _))) v
      bound := fun U => by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (w U),div_le_iff₀ (w U),one_mul]
        exact q U
      depends := fun U V h => by
        have y : tilt β S U = tilt β S V := by
          refine prod_congr rfl fun e l => ?_
          rcases e with ⟨x,j⟩
          obtain ⟨rfl',xt⟩ := a _ l
          change j = i at rfl'
          subst j
          rw [mark_slice i x U V (fun y t e' m => h y t (e'.trans xt) m)]
        rw [ps U V h,y] }
  refine ⟨u.le,[X],fun U => ?_⟩
  have g := div_mul_cancel₀ (P U) (v U)
  rw [Complex.ofReal_mul] at g
  simp only [X,Layer.cons,Layer.nil,mul_one,Complex.ofReal_mul]
  exact g.symm.trans (by ring)

#print axioms Controlled.product
#print axioms Controlled.spectators
#print axioms Controlled.bound
#print axioms controlled

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
