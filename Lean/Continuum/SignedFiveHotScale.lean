import SignedFiveHotCensus
/-! For a physical observable each mark costs three powers of M and each derivative costs two. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {A Z₀ : ℝ} {X : Samples n}

lemma heat_scale_ge (q : Mesh 1) (a : 1 ≤ D) (d : ℕ) :
    1 ≤ D * heatFee d * scaleCount q ^ 2 :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a (heat_ge d))
    (one_le_pow₀ (by linarith [ref_ge q]))

lemma BJet.rescale (a : BJet (betaCell q) D h ((A / scaleCount q)^n*K) f)
    (y : 1 ≤ D) (v : 0 ≤ K) (p₀ : 0 ≤ A) :
    BJet (betaCell q) D h (scaleFee h n K * A^n * scaleCount q^(3*n))
      (fun b => microScale b ^ n * f b) := by
  have e := count_positive q
  apply (a.physical y (by positivity) n).more (zero_le_one.trans y)
  rw [show 4*n = n+3*n by omega,pow_add,div_pow]
  apply le_of_eq
  unfold scaleFee
  have g : scaleCount q ^ n ≠ 0 := (pow_pos e n).ne'
  field_simp

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {P : ι → ℝ → ℂ}

def SurfaceBound (G₁ : Filter ι) (Q : ι → Mesh 1) (n h : ℕ) (P : ι → ℝ → ℂ) :=
  ∃ V K : ℝ, 0 ≤ V ∧ ∀ᶠ i in G₁, BJet (betaCell (Q i)) (V*scaleCount (Q i)^2)
    h (K*scaleCount (Q i)^n) (P i)

end YMCS.Marked.Shell.LocalPhase
end
