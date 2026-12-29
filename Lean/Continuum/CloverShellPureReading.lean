import CloverShellReading
/-! A single logarithm is saved for all nonempty separated products in the pure theory. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}

def purePrice (B α A : ℝ) (n : ℕ) (r : Mesh 1) :=
  r.a/4 + (4 * B / r.a^3) *
    ((2*(A + ((4*n+16:ℕ):ℝ) * Real.log (beta 1 r.a)) / α + 2*B) / r.a^3)^(n-1)

lemma pure_price (B α A : ℝ) (n : ℕ) (r : Mesh 1) (q : 1 ≤ beta 1 r.a) :
    readingPrice 0 B α A n r = purePrice B α A n r := by
  have h := zero_cost q r.sides n α A
  rw [ratio_zero _ (beta_pos r).le,mul_one] at h
  simp only [readingPrice,purePrice,headPrice,otherPrice,threshold,allowance,
    ratio_zero _ (beta_pos r).le,h,mul_one]
  ring

theorem pure_read : ∃ B α A : ℝ, 0 < B ∧ 0 < α ∧ 0 ≤ A ∧
    ∀ n : ℕ, 1 ≤ n → ∀ X ∈ separated n, ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ p : Fin n → Label, ‖localRead 0 p o‖ ≤ purePrice B α A n o.grid := by
  obtain ⟨B,α,A,g,y,z,q⟩ := moving_gain 0
  refine ⟨B,α,A,g,y,z,fun n j X h => ?_⟩
  have t : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  have a : Tendsto (fun o : Observation 1 n => o.grid.a)
      (approach fieldNode X) (𝓝 0) := t.fst_nhds
  filter_upwards [q n j X h,(large_beta (r:=Observation.grid) a).eventually
    (eventually_ge_atTop 1)] with o b e p
  exact (b p).trans_eq (pure_price _ _ _ _ _ e)

end YMCS.Marked.Shell
end
