import CloverShellCommon
/-! The maximal fractional grid spacing tends to zero on the fixed physical torus. -/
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
variable {ε : ℝ} {c : Fin n → Site N}

def width (N : Shape) := univ.sup' (show (univ : Finset Axis).Nonempty from
  ⟨0,mem_univ _⟩) (fun i => (1:ℝ) / (N i).val)

lemma fine_width (N : Shape) : Fine N (width N) :=
  fun i => le_sup' (fun j => (1:ℝ) / (N j).val) (mem_univ i)

lemma width_pos (N : Shape) : 0 < width N :=
  lt_of_lt_of_le (one_div_pos.mpr (show (0:ℝ) < (N 0).val by exact_mod_cast (N 0).property))
    (fine_width N 0)

lemma width_le (q : Fine N ε) : width N ≤ ε :=
  sup'_le _ _ fun i _ => q i

theorem width_tends (h : L ∈ sizes) :
    Tendsto (fun r : Mesh 1 => width r.sides) (approach thermalNode L) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun _ e => Eventually.of_forall fun _ => e.trans (width_pos _)
  intro e b
  filter_upwards [fine_eventually h (half_pos b)] with r q
  exact (width_le q).trans_lt (half_lt_self b)

end YMCS.Marked.Shell
end
