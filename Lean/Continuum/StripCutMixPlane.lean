import StripCutMixLawPlane
/-! Infinite volume limit of the matrix of actual signed two-slice expectations under the scalar five-box hypothesis. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}

def PhysicalMixed (g : ℝ) (k : ℤ) (R μ : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ U : FamilyTests α R L, ∃ σ φ Z E, Iteration g k U μ σ φ Z E

theorem combine_mixed {S : Spectrum (box G R)} (r : 0 < R) (d : Fixed g k G R S)
    (f : Common (box G R) μ) : PhysicalMixed g k R μ := by
  intro α p e L a l U
  obtain ⟨σ,Z,P,v,c,w⟩ := d.list p e r a U μ
  obtain ⟨φ,E,s,o⟩ := w.outer l f
  exact ⟨σ,φ,Z,E,v,s,c,o,fun _ b => (o.positive w l s b).gram,o.spectral w l s f⟩

theorem physical_mixed (q : 0 < g) (r : 0 < R) (v : Candidate g k G)
    (d : TrueLimit g k G) {D : ℕ} (w : Result (box G R) D) :
    ∃ μ : ℝ, 0 < μ ∧ PhysicalMixed g k R μ := by
  obtain ⟨S⟩ := candidate_spectrum v q r
  have h : Fixed g k G R S :=
    fun _ a e _ _ h l => fixed_mixed (any_profile v d a e) a e q r h l S
  obtain ⟨μ,m,b⟩ := countable_result w
  exact ⟨μ,m,combine_mixed r h b⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
