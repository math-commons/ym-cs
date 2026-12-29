import SeamTilt
/-!
# The centered mixed reading is the actual derivative under a microscopic tilt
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
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}

lemma centered (N : Shape) (k : ℤ) (u : 0 < β) :
    probe β k 1 (total N β k) = 0 := by
  let G : Test N := ∑ e : Place N, square e
  have h (U : Torus.Field N) : G U = Torus.energy U := by
    simp only [G,ContinuousMap.sum_apply,square,ContinuousMap.coe_mk,sum_mark]
  have y : probe β k 1 G = ↑(energySum k N β) := by
    rw [plain]
    simp only [h]
    exact real_mean N k u
  have e : total N β k = adjust N β k G := by
    ext U
    simp [total_value,adjust,h]
  rw [e,adjust,map_smul,map_sub,map_smul,one N k u.le,y,Complex.real_smul,Complex.real_smul,
    mul_one,sub_self,mul_zero]

lemma normalized (N : Shape) (k : ℤ) (u : 0 ≤ β) :
    mixed β k (1 : Probe N) 0 0 = 1 := by
  rw [mixed_origin]
  simpa using unit (β:=β) k (1 : Probe N) ▸ one N k u

theorem tangent (Y : Probe N) (k : ℤ) (u : 0 < β) :
    HasDerivAt (fun x : ℝ => expectation (tilt N β x) k Y)
      (probe β k Y (total N β k)) 0 := by
  have a := normalized N k u.le
  have w := (differential β k Y 0 0).div (differential β k 1 0 0)
    (by rw [a]; exact one_ne_zero)
  simp only [zero_add,mixed_first,centered N k u,a,mul_one,mul_zero,sub_zero,one_pow,
    div_one] at w
  rw [← Complex.ofReal_zero] at w
  apply w.comp_ofReal.congr_of_eventuallyEq
  have q : Continuous (tilt N β) := by unfold tilt; fun_prop
  have z : 0 < tilt N β 0 := by simpa [tilt] using u
  filter_upwards [q.continuousAt.eventually (lt_mem_nhds z)] with x e
  exact tilted_reading Y k u.le e.le

def changeRate (Y : Probe N) (k : ℤ) (β : ℝ) :=
  (-1 / (β / V N)) • probe β k Y (total N β k)

theorem derivative (Y : Probe N) (k : ℤ) (u : 0 < β) :
    HasDerivAt (fun x : ℝ => expectation x k Y) (changeRate Y k β) β := by
  let f := fun x : ℝ => (β-x)/(β / V N)
  have e : HasDerivAt f (-1 / (β / V N)) β :=
    ((hasDerivAt_id' β).const_sub β).div_const _
  have s : f β = 0 := by simp [f]
  have h := tangent Y k u
  rw [← s] at h
  apply (h.scomp β e).congr_of_eventuallyEq
  filter_upwards with x
  simp only [Function.comp_apply,tilt,f,div_mul_cancel₀ _ (div_pos u (Vpos N)).ne',
    sub_sub_cancel]

#print axioms centered
#print axioms normalized
#print axioms tangent
#print axioms derivative

end Seam

end YMCS.Marked.FiniteLevel.Flow
