import CloverResponseMoving
import CloverResponseTelescope
/-! Exact formula for separated marked readings in fixed physical neighborhoods, with a signed correction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def exteriorRead (δ : ℝ) (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  prodMean (beta 1 o.grid.a) k
    (fun i => relax (rooms δ o i) (beta 1 o.grid.a) (probes k p o i))

def totalDebit (δ : ℝ) (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  ∑ i, debit (rooms δ o i) (beta 1 o.grid.a) k (probes k p o i)
    (others (rooms δ o) (probes k p o) (beta 1 o.grid.a) i)

theorem scoped_read (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ) :
    ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ k : ℤ, ∀ p : Fin n → Label,
        localRead k p o = exteriorRead δ k p o + totalDebit δ k p o := by
  filter_upwards [moving_islands h b v] with o g k p
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp (replace_all (g k p) _ k))

theorem pure_scoped (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ) :
    ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ p : Fin n → Label, localRead 0 p o = exteriorRead δ 0 p o := by
  filter_upwards [moving_islands h b v] with o g p
  exact pure_all (g 0 p) _

end YMCS.Marked.Replicas
end
