import JetProjectedError
/-!
# The imaginary part of the principal Gaussian term costs one inverse coupling

The retained real rows have real means and covariances. The weighted
deletion estimates apply before any sum over the blocking scales.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Marked.Rows TagMoment Torus Torus.Vacuum Response
variable {ι α : Type} [Fintype ι] {n : ℕ} {P : Parameters}
    (V : Input ι α Colour.Triple ℂ) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P)

namespace Leading

variable {η r : ℝ}

theorem mean_leading (tag : α → Option (Fin 1)) (b : Leading ι 1 s)
    (e : SameJets V tag v s b) (h : b.weak s η) :
    |(base V P tag v s 0).im| ≤ η * loadFactor P.t P.δ 2 := by
  letI := b.count
  letI := b.order
  obtain ⟨u,w⟩ := RootError.disk h le_rfl (fun _ => le_rfl)
  have q := quiet_projection b.W b.t h b.quiet
  have d := delete_mean_degree b.W P s b.row b.j b.t b.hit h 0 2
  rw [gaussian_mean b.W P b.j b.t b.u s b.row u b.hit b.quiet,
      gaussian_mean b.W P b.j b.t b.w s b.row w b.hit q] at d
  have a := (Complex.abs_im_le_norm _).trans d
  change |(base b.W P b.t b.u s 0 - base b.W P b.t b.w s 0).im| ≤ _ at a
  rw [Complex.sub_im,b.real.base_zero b.row w q,sub_zero] at a
  rw [base,e.quad_eq]
  exact a

theorem pair_leading (tag : α → Option (Fin 2)) (b : Leading ι 2 s)
    (e : SameJets V tag v s b) (h : b.Separated s η r) :
    |(covariance (gaussian ι P) (quadField V P tag v s 0)
      (quadField V P tag v s 1)).im| ≤ η * Real.exp (-r) * loadFactor P.t P.δ 4 := by
  letI := b.count
  letI := b.order
  obtain ⟨X,d,p,L,D,ρ,hr,nn,inc,diam,c,cost⟩ := h
  obtain ⟨u,w⟩ := RootError.disk c hr nn
  have q := quiet_projection b.W b.t c b.quiet
  have a := delete_pair_degree b.W P s b.row b.j b.t b.hit nn inc diam c hr 4
  rw [gaussian_pair b.W P b.u s b.row u b.j b.t b.hit b.quiet,
    gaussian_pair b.W P b.w s b.row w b.j b.t b.hit q] at a
  have t := (Complex.abs_im_le_norm _).trans a
  have z : (covariance (gaussian ι P) (quadField b.W P b.t b.w s 0)
      (quadField b.W P b.t b.w s 1)).im = 0 := by
    rw [covariance,Complex.sub_im,b.real.product_zero b.row w q,Complex.mul_im]
    have e₀ := b.real.base_zero b.row w q 0
    have e₁ := b.real.base_zero b.row w q 1
    unfold base at e₀ e₁
    rw [e₀,e₁,zero_mul,mul_zero,add_zero,sub_zero]
  rw [Complex.sub_im,z,sub_zero] at t
  rw [e.quad_eq,e.quad_eq]
  refine t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg cost)) c.nn) ?_)
  exact pow_nonneg (mul_nonneg (div_nonneg (coefficient_pos _).le
    (P.tp.trans_le P.td).le) P.tp.le) _

#print axioms mean_leading
#print axioms pair_leading
end Leading
end YMCS.Curvature.Jet
end
