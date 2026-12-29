import TorusStressRowTest
import TorusStressMixedFloor
/-! A test involving the integrated remainder and signed mixed covariances, without a bare Wilson derivative limit. -/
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

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

def TriangularTest (k : ℤ) (L : Period) : Prop :=
  (∃ z, contactMean k L z) ∧ ∃ a : ℝ, a ≠ 0 ∧
    Wedges (approach thermalNode L) (weight a (fun q => feedback q k))

theorem contactMean.rows (w : contactMean k L z) (f : Replicas.Profile k P)
    (h : Regular P) (e : L ∈ sizes) (v : a ≠ 0) :
    Tendsto (firstReal k) (approach thermalNode L)
      (𝓝 ((-2 * stress P L 1 - z)/(3*∏ i, L i))) ↔
    Wedges (approach thermalNode L) (weight a (fun q => feedback q k)) :=
  (w.mark f h e).rows v

theorem first_iff_triangles (k : ℤ) :
    FirstEstimate k ↔ ∀ L ∈ sizes, TriangularTest k L := by
  obtain ⟨P,h,f⟩ := actual k
  constructor
  · intro w L e
    obtain ⟨A,g⟩ := point_data w
    have m : markMean k L (A L) := g.mean e
    exact ⟨⟨_,m.contact f h e⟩,1,one_ne_zero,(m.rows one_ne_zero).mp (g L e)⟩
  intro w L e
  obtain ⟨⟨z,c⟩,a,m,r⟩ := w L e
  exact ⟨_,(c.rows f h e m).mpr r⟩

theorem fixed_iff_triangles (k : ℤ) (a : 0 < x) (b : 0 < y) :
    FixedTorusLimit x k y ↔ (∀ L ∈ sizes, TriangularTest k L) ∧ SeparatedProducts k := by
  rw [clover_criterion k a b,first_iff_triangles]

theorem fixed_by_floor (k : ℤ) (a : 0 < x) (b : 0 < y)
    (w : ∀ L ∈ sizes, ∃ z, contactMean k L z)
    (m : ∀ L ∈ sizes, ∃ s : ℝ, s ≠ 0 ∧ MixedFloor k L s)
    (r : SeparatedProducts k) : FixedTorusLimit x k y := by
  refine (fixed_iff_contact k a b).mpr ⟨?_,r⟩
  intro L e
  obtain ⟨s,h,d⟩ := m L e
  exact d.test h (w L e)

end YMCS.Marked.Stress
end
