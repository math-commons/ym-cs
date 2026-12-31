import JetQuadraticBulk
import JetDeletePair
/-!
# Spatial estimates for the quadratic phase and its complement

Both estimates are of order six. Replacing the whole response by
this one term without a further argument would lose an entire order.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open Torus Torus.Vacuum Torus.Vacuum.Slice
open LocalRoot RootError
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (s : Spare P) (row : Row V (twice P s))

variable (j : Fin 2 ↪ ι) (tag : α → Option (Fin 2)) {v w : α → ℂ}
  (hit : Support V j tag)
variable {Y : Type} [DecidableEq Y] [PseudoMetricSpace Y]
  {p : ι → Y} {L : α → Finset Y} {D : α → ℝ} {ρ η : ℝ}
  (nn : ∀ a, 0 ≤ D a) (inc : ∀ a, ∀ x ∈ V.S a, p x ∈ L a)
  (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)

open Response
variable (rate : ∀ a, ‖v a‖ * Real.exp (ρ * D a) ≤ 1) (hr : 0 ≤ ρ)
include row hit nn inc diam rate hr

theorem kernel_prices (q : Quiet V tag v) :
    let w := Response.keep V tag v
    let price := Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (coefficient 6 / P.δ * P.t)^6
    ‖pairResponse V P tag w s 0 1‖ ≤ price ∧
    ‖pairResponse V P tag v s 0 1 - pairResponse V P tag w s 0 1‖ ≤ price := by
  let w := Response.keep V tag v
  have r (a) : ‖w a‖ * Real.exp (ρ * D a) ≤ 1 := by
    unfold w Response.keep
    split
    · exact rate a
    simp
  have a : Change v w D ρ 1 := by
    refine ⟨zero_le_one,rate,fun a ne => ⟨?_,rate a⟩⟩
    unfold w Response.keep at ne ⊢
    split
    · exact (ne (if_pos (by assumption)).symm).elim
    rfl
  have b : Change w 0 D ρ 1 := ⟨zero_le_one,r,fun a _ => ⟨rfl,r a⟩⟩
  have z : pairResponse V P tag 0 s 0 1 = 0 := by
    have k (x) : quadField V P tag 0 s x = 0 := by
      rw [← Y_two]
      funext X
      simp [Response.Y,Response.part,item]
    simp [pairResponse,bothTwo,Response.Y,Response.part,item,k,base]
  have q₁ := keep_quiet V tag v
  have q₀ : Quiet V tag 0 := fun _ _ _ => Or.inl rfl
  have d := delete_pair V P s row j tag hit nn inc diam b hr q₁ q₀
  have e := delete_pair V P s row j tag hit nn inc diam a hr q q₁
  rw [z,sub_zero,one_mul] at d
  rw [one_mul] at e
  exact ⟨d,e⟩

#print axioms kernel_prices
end YMCS.Curvature.Jet
end
