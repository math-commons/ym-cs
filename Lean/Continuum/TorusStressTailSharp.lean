import TorusStressTailBack
/-! The least uniform tail index is precisely the maximum ground multiplicity on each nonempty compact spatial region. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}

def DecayAbove (k : ℤ) (V : Region) (d : ℕ) :=
  ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧ Near V (LateBound k d μ C)

lemma tail_iff_cutoff (c : IsCompact V) (e : V ⊆ spatial) :
    DecayAbove k V d ↔ CutoffBand k V d := by
  constructor
  · rintro ⟨μ,C,p,_,b⟩
    obtain ⟨ε,z,h⟩ := b.tube
    exact ⟨μ,p,ε,z,fun w a q g => (h w a q g).suppression⟩
  intro w
  obtain ⟨μ,p,v⟩ := cutoff_free w
  obtain ⟨C,r,a⟩ := mass_cap k c e
  obtain ⟨ε,b,f⟩ := v.meet a
  refine ⟨μ,C,p,r,ε,b,fun u g q h i _ s => ?_⟩
  exact late_bound (f u g q h i).1 p (f u g q h i).2 s

theorem tail_iff_count (f : Replicas.Profile k P) (h : Regular P)
    (S : Spectrum (rect P)) (c : IsCompact V) (e : V ⊆ spatial) :
    DecayAbove k V d ↔ ∀ w ∈ V, groundCount S w ≤ d :=
  (tail_iff_cutoff c e).trans (cutoff_iff_count f h S c e)

end YMCS.Marked.Stress
end
