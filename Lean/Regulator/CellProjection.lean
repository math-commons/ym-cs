import CellAverage
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
variable {I J G : Type} [Fintype I] [Fintype J]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν]

/-- A time-link rotation. The relation keeps track of the side on
which the representation acts. -/
structure Rotation (G J : Type) [Group G] [TopologicalSpace G] [Fintype J]
    (ρ : G → Matrix J J ℂ) : Prop where
  smooth : ∀ i j, Continuous (fun g => ρ g i j)
  cancel : ∀ a b, (ρ a)ᴴ * ρ (a*b) = ρ b

variable [Group G] [MeasurableMul G] [ν.IsMulLeftInvariant]
    {ρ : G → Matrix J J ℂ} {act : G → X → X}
    [FirstCountableTopology X] [LocallyCompactSpace X]

def step (K : X → X → ℂ) (act : G → X → X) (ρ : G → Matrix J J ℂ)
    (y x : X) (g : G) : Matrix J J ℂ :=
  K y (act g x) • ρ g

def Cleaves (A : X → X → G → Matrix J J ℂ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Q : X → Matrix D J ℂ),
    (∀ i j, Continuous (fun x => Q x i j)) ∧
    ∀ y x i j, ((Q y)ᴴ * Q x) i j = ∫ g, A y x g i j ∂ν

theorem projection (k : Expansion K) (r : Rotation G J ρ)
    (c : Continuous act.uncurry)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x) :
    Cleaves ν (step K act ρ) := by
  obtain ⟨I',i',φ,p,d⟩ := k
  let u (i : I' × J) (j : J) (x : X) (g : G) := φ i.1 (act g x) * ρ g i.2 j
  have v (i : I' × J) (j : J) :
      Continuous (Function.uncurry (u i j)) :=
    ((p _).comp (c.comp continuous_swap)).mul ((r.smooth _ _).comp continuous_snd)
  let Q (x : X) : Matrix (I' × J) J ℂ := Matrix.of fun i j => ∫ g, u i j x g ∂ν
  refine ⟨I' × J,inferInstance,Q,fun i j => cont ν (v i j),?_⟩
  intro y x i j
  have e (i : I' × J) (j : J) (x : X) : Continuous (u i j x) :=
    (v i j).comp (continuous_const.prodMk continuous_id)
  simp only [Q,mul_apply,conjTranspose_apply,of_apply,Complex.star_def]
  rw [gram_integral ν (fun b => e b i y) (fun b => e b j x)]
  apply orbit ν
  intro a b
  have q := congrArg (fun M => M i j) (r.cancel a b)
  change ((ρ a)ᴴ * ρ (a*b)) i j = ρ b i j at q
  rw [Fintype.sum_prod_type]
  simp only [step,Matrix.smul_apply,smul_eq_mul]
  rw [← s a y (act b x),← m,d,← q,mul_apply,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [u,conjTranspose_apply,Complex.star_def,map_mul]
  ring

end Bridge

end
end YMCS.Torus
