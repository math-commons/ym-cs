import LoopStepGasSlope
/-!
# Finite subfamilies, monotonicity and the weight of preoccupied slots
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

variable {ι : Type} {s t : List ι}

omit [Fintype κ] in
theorem activate_finite [Finite ι] (f : ι → ℝ → ℂ) (L c : ι → ℝ)
    (hl : ∀ i, 0 < L i) (hc : ∀ i, 0 < c i)
    (g : ∀ i, Continuous (f i))
    (ini : ∀ i, ‖f i 0‖ < L i)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ i, ‖f i t‖ ≤ envelope (L i) (c i) t) →
      ∀ i, DifferentiableAt ℝ (f i) t ∧
        ‖deriv (f i) t‖ ≤ c i * envelope (L i) (c i) t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, ‖f i t‖ < envelope (L i) (c i) t := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  refine activate f L c hl hc ?_ continuous_of_discreteTopology
    continuous_of_discreteTopology ini bound
  rw [continuous_iff_continuousAt]
  rintro ⟨i,t⟩
  rw [ContinuousAt,nhds_prod_eq,nhds_discrete ι,pure_prod,tendsto_map'_iff]
  exact (g i).continuousAt

theorem bill_mono (P : ι → Piece E V κ) (w z : ι → ℂ) (J : ι → Finset E)
    (B : Finset E) (h : t.Sublist s) :
    (t.map (bill P w z J t B)).sum ≤ (s.map (bill P w z J s B)).sum := by
  apply le_trans _ ((h.map _).sum_le_sum ?_)
  · apply List.sum_le_sum
    intro i _
    simp only [bill]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (P i).cost_nn)
    split
    · exact toll_mono P z _ h
    exact le_rfl
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact bill_nn .. 

theorem Pool.sublist {P : ι → Piece E V κ} {z : ι → ℂ} {a L : ℝ} {f : Reading E V}
    (u : Pool a L P z s f) (h : t.Sublist s) : Pool a L P z t f :=
  fun _ e => u _ (e.trans h)

omit [Fintype κ] in
theorem envelope_eq (L a d b t : ℝ) (B : Finset E) :
    envelope (L*Real.exp (a*B.card)) (d + b*B.card) t =
      envelope L d t * Real.exp ((a+2*b*t)*B.card) := by
  rw [envelope,envelope,mul_assoc L,mul_assoc L,← Real.exp_add,← Real.exp_add]
  ring_nf

end Gas

end Step

#print axioms Step.Gas.activate_finite
#print axioms Step.Gas.bill_mono
#print axioms Step.Gas.Pool.sublist
#print axioms Step.Gas.envelope_eq

end YMCS.Torus.WilsonLoop.Time
