import CellProjection
import LatticeTrace
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

lemma flip {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [SecondCountableTopology G] [BorelSpace G] [Group G] [IsTopologicalGroup G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {f : G → ℂ} (c : Continuous f) :
    (∫ g, f g⁻¹ ∂ν) = ∫ g, f g ∂ν := by
  let F (x y : G) := f (x⁻¹*y)
  have h : Continuous (Function.uncurry F) :=
    c.comp (continuous_fst.inv.mul continuous_snd)
  rw [← orbit ν F f (fun x y => by simp [F]),
    integral_integral_swap (h.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact (orbit ν (fun x y => F y x) (fun g => f g⁻¹)
    (fun x y => by simp [F,mul_assoc])).symm

variable {E : Type} [Fintype E]

def temporal (s t : E → S) (β : ℝ) (n : ℕ) (ρ : (S → SU) → Matrix J J ℂ)
    (y x : E → SU) (v : S → SU) :=
  step (bond β n) (rotate s t) ρ y x v⁻¹

lemma bond_continuous (β : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (bond (E := E) β n)) := by
  apply continuous_finsetProd
  intro e _
  have h : Continuous (fun p : (E → SU) × (E → SU) => p.2 e * (p.1 e)⁻¹) := by fun_prop
  have u := Complex.continuous_re.comp h.subtype_val.matrix_trace
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    ((continuous_const.add ((continuous_const.mul
      (continuous_const.add (u.div_const _))).div_const _)).pow n))

theorem cleavage (s t : E → S) {β : ℝ} (p : 0 ≤ β) (n : ℕ)
    {ρ : (S → SU) → Matrix J J ℂ} (q : Rotation _ _ ρ) :
    Cleaves (Measure.pi (fun _ => haar)) (temporal s t β n ρ) := by
  obtain ⟨D,d,Q,c,h⟩ := projection (Measure.pi (fun _ => haar)) (bond_expansion p n)
    q (rotate_continuous s t) (rotate_mul s t) (bond_rotate s t β n)
  refine ⟨D,d,Q,c,?_⟩
  intro y x i j
  rw [h]
  symm
  refine flip (Measure.pi (fun _ : S => haar))
    (f := fun g => step (bond β n) (rotate s t) ρ y x g i j) ?_
  simp only [step,Matrix.smul_apply,smul_eq_mul]
  exact ((bond_continuous β n).comp (continuous_const.prodMk
    ((rotate_continuous s t).comp (continuous_id.prodMk continuous_const)))).mul
      (q.smooth i j)

end Bridge

end
end YMCS.Torus
