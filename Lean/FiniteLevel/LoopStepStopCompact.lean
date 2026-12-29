import LoopStepStopBarrier
/-!
# Simultaneous activation over a compact family of allowed fillings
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

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]

theorem activate (f : ι → ℝ → ℂ) (L c : ι → ℝ)
    (hl : ∀ i, 0 < L i) (hc : ∀ i, 0 < c i)
    (g : Continuous (fun x : ι × ℝ => f x.1 x.2))
    (l : Continuous L) (a : Continuous c)
    (ini : ∀ i, ‖f i 0‖ < L i)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ i, ‖f i t‖ ≤ envelope (L i) (c i) t) →
      ∀ i, DifferentiableAt ℝ (f i) t ∧
        ‖deriv (f i) t‖ ≤ c i * envelope (L i) (c i) t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, ‖f i t‖ < envelope (L i) (c i) t := by
  let bad := {x : ι × ℝ | envelope (L x.1) (c x.1) x.2 ≤ ‖f x.1 x.2‖}
  have k : IsClosed bad := by
    apply isClosed_le _ g.norm
    unfold envelope
    fun_prop
  have compact := (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).inter_right k
  intro t ht i
  by_contra! h
  obtain ⟨⟨j,u⟩,⟨⟨_,y⟩,b⟩,m⟩ := compact.exists_isMinOn
    (show ((Set.univ ×ˢ Set.Icc (0:ℝ) 1) ∩ bad).Nonempty from
      ⟨(i,t),⟨Set.mem_univ _,ht⟩,h⟩) continuous_snd.continuousOn
  change u ∈ Set.Icc (0:ℝ) 1 at y
  change envelope (L j) (c j) u ≤ ‖f j u‖ at b
  have z : 0 < u := y.1.lt_of_ne (by
    intro e
    subst u
    exact (not_lt.mpr (by simpa [envelope] using b)) (ini j))
  have q (i : ι) (s : ℝ) (r : s ∈ Set.Ico (0:ℝ) u) :
      ‖f i s‖ < envelope (L i) (c i) s := by
    by_contra! e
    exact r.2.not_ge (m (show (i,s) ∈ (Set.univ ×ˢ Set.Icc (0:ℝ) 1) ∩ bad from
      ⟨⟨Set.mem_univ _,r.1,r.2.le.trans y.2⟩,e⟩))
  apply b.not_gt
  apply before_first (hl j) (hc j) z _ (q j)
  intro s r
  apply bound s ⟨r.1,r.2.trans y.2⟩ _ j
  intro v
  have closed : IsClosed {x : ℝ | ‖f v x‖ ≤ envelope (L v) (c v) x} := by
    apply isClosed_le (g.comp (continuous_const.prodMk continuous_id)).norm
    unfold envelope
    fun_prop
  have p : Set.Ico (0:ℝ) u ⊆ {x : ℝ | ‖f v x‖ ≤ envelope (L v) (c v) x} :=
    fun x h => (q v x h).le
  have d := closure_minimal p closed
  rw [closure_Ico z.ne] at d
  exact d r

end Gas

end Step

#print axioms Step.Gas.activate

end YMCS.Torus.WilsonLoop.Time
