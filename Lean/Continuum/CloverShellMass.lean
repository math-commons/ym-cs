import CloverShellWeight
/-! The visible determinant has squared norm between one and the old absolute-ratio bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

def massAt (T : Set (Site N)) (β : ℝ) (k : ℤ) := power β (marginal T β k)

lemma mass_mono (a : S ⊆ T) (β : ℝ) (k : ℤ) :
    massAt T β k ≤ massAt S β k :=
  Replicas.monotone a β (weight_cont _ _ _)

lemma mean_marginal (p : 0 ≤ β) (k : ℤ) (T : Set (Site N)) :
    expectation β 0 (marginal T β k) = 1 := by
  have h := signed_test p k (f:=fun _ => (1:ℂ)) continuous_const
    (show Detached T (fun _ => (1:ℂ)) from fun _ _ => rfl)
  simp only [mul_one] at h
  exact h.symm.trans (avg_const (z_ne N k p) 1)

lemma mass_lower (p : 0 ≤ β) (k : ℤ) (T : Set (Site N)) :
    1 ≤ massAt T β k := by
  have q := schwarz β (marginal_cont T β k) (h:=fun _ => (1:ℂ)) continuous_const
  have h : power β (fun _ : Field N => (1:ℂ)) = 1 := by
    rw [← square_power]
    simp only [map_one,mul_one,avg_const (z_ne N 0 p),norm_one]
  simpa only [massAt,mul_one,mean_marginal p,norm_one,one_pow,h] using q

lemma relax_empty (β : ℝ) (f : Field N → ℂ) : relax ∅ β f = f := by
  funext U
  have e (V : Field N) : refresh ∅ U V = U := by funext x; simp [refresh]
  have b : density β 0 U ≠ 0 := by rw [zero_density]; exact_mod_cast (gauge_pos β U).ne'
  simp [relax,patch,e,mul_div_cancel_left₀ _ b]

theorem mass_loss (a : S ⊆ T) (q : 0 ≤ β) (k : ℤ) :
    power β (fun U => marginal S β k U - marginal T β k U) =
      massAt S β k - massAt T β k :=
  nested_difference a q (weight_cont _ _ _)

end YMCS.Marked.Shell
end
