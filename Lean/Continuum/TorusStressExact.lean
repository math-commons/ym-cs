import TorusStressAverage
/-! Equivalence to the original one-point target. The sign and contact limit may be chosen separately at each shape. -/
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

def ContactTest (k : ℤ) (L : Period) : Prop :=
  (∃ z, contactMean k L z) ∧ ∃ a : ℝ, a ≠ 0 ∧
    NoDrop (approach thermalNode L) (weight a (fun q => mark q k))

lemma markMean.read (w : markMean k L z) (v : a ≠ 0)
    (d : NoDrop (approach thermalNode L) (weight a (fun q => mark q k))) :
    Tendsto (firstReal k) (approach thermalNode L) (𝓝 z) := by
  have m : MeanLimit (approach thermalNode L) (fun q => thru (mark q k)) z := w
  have g := (m.scaled a).read (d.pinch ((thru_mark k).weighted a))
  exact ((undo_weight (M:=fun q => mark q k 1) v).mp g).congr fun q => mark_unit q k

theorem contactMean.read (w : contactMean k L z) (f : Replicas.Profile k P)
    (h : Regular P) (e : L ∈ sizes) (v : a ≠ 0)
    (d : NoDrop (approach thermalNode L) (weight a (fun q => Stress.mark q k))) :
    Tendsto (firstReal k) (approach thermalNode L)
      (𝓝 ((-2 * stress P L 1 - z)/(3*∏ i, L i))) :=
  (w.mark f h e).read v d

theorem first_iff_contact (k : ℤ) :
    FirstEstimate k ↔ ∀ L ∈ sizes, ContactTest k L := by
  obtain ⟨P,h,f⟩ := actual k
  constructor
  · intro w L e
    obtain ⟨A,g⟩ := point_data w
    exact ⟨⟨_,markMean.contact f h e (g.mean e)⟩,1,one_ne_zero,g.drop e 1⟩
  intro w L e
  obtain ⟨⟨z,c⟩,a,m,r⟩ := w L e
  exact ⟨_,c.read f h e m r⟩

theorem fixed_iff_contact (k : ℤ) (a : 0 < x) (b : 0 < y) :
    FixedTorusLimit x k y ↔ (∀ L ∈ sizes, ContactTest k L) ∧ SeparatedProducts k := by
  rw [clover_criterion k a b,first_iff_contact]

end YMCS.Marked.Stress
end
