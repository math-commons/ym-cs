import StripCutMixFreeOuter
/-! Unconditional common subsequences for all ordered pairs of bounded slice tests and reflected sums at arbitrary positive times. No strict spectral exclusion is asserted. -/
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
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

theorem live_list (S : Spectrum (box G R)) (v : Candidate g k G) (d : TrueLimit g k G) (q : 0 < g)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (a : ∀ i, 0 < L i) (U : FamilyTests α R L) (μ : ℝ) :
    ∃ σ Z P, (∀ i, StrictMono (σ i)) ∧ Inner g k U σ Z ∧ Expansion S L k μ P Z ∧ AllLive S L P := by
  choose σ Q s m t using fun i => fixed_live (any_profile v d p e) p e q r (a i) (a i) S (fun j => U j i)
  have w := fun i b (v : 0 < b) (h : b < L i) =>
    t i (L i) b μ v h _ _ (arc p e r (s i) (sub_pos.mpr h)) (arc p e r (s i) v)
  exact ⟨σ,fun i b => recover (value (S.L (L i) (L i)) (Q i) k μ (L i) b),Q,s,
    fun i b v h => (w i b v h).1,⟨fun i j => (m i j).1.1,fun i b v h => (w i b v h).2.1,
    fun i b v h => (w i b v h).2.2⟩,m⟩


theorem actual_plane (k : ℤ) (q : 0 < g) (r : 0 < R) :
    Reflected g k R 0 := by
  obtain ⟨G,S,v,d,_⟩ := actual_mixed k q r
  intro α p e L a l U
  obtain ⟨σ,Z,P,t,c,u,h⟩ := live_list S v d q p e r a U 1
  obtain ⟨φ,E,s,o⟩ := u.free_outer l h one_pos
  have j := o.free_spectral u l s h one_pos
  obtain ⟨V,x⟩ := j.matrix_gap
  exact ⟨σ,φ,Z,E,V,⟨t,s,c,o,fun _ b => (o.positive u l s b).gram,j⟩,
    o.reflection u l s one_pos,x⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
