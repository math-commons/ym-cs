import CutOperator
import CutActualGrid

/-!
# Mix integrated scores and thermal cut estimates on the same finite grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Torus.ObservationGrid Strip.Cutoff LimitRank
open YMCS.Marked
variable {α w : ℕ → ℝ} {g R x y c : ℝ} {k : ℤ} {l r : ℕ} {P : Period → ℝ}
  {X : ℕ → ℝ} {T : Tower α w g k R x y}

variable {n : ℕ} {M : ℝ}

def ScoreShape (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R x y : ℝ) (r : ℕ) (M : ℝ) :=
  ∃ T : Tower α w g k R x y, ∃ᶠ i in atTop, OperatorTest (T.panel i) (α i / R) r M

theorem ScoreShape.above (o : ScoreShape α w g k R x y r M) (a : Profile α w g k P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (s : 0 < x) (v : 0 < y) (h : HeatList (fun t => box P R t x y) X) :
    Above X r M := by
  obtain ⟨T,b⟩ := o
  have z := tendsto_pi_nhds.mp ((T.data a j e q s v).ordered h)
  have k₀ := le_of_tendsto_of_tendsto_of_frequently (z r) ((z 0).const_mul (exp (-M)))
    (b.mono fun i l => l.bound (div_pos (j i) q) _)
  apply transfer_test h one_pos
  rw [thermal,rpow_one,rpow_one,mul_one,div_le_iff₀ h.top]
  exact k₀

def MixedGrid (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (r n : ℕ) :=
  Anchors α w g k R r ∧ ∀ z ∈ testShapes r n,
    ScoreShape α w g k R z.1 z.2 r (meshRate r) ∨
      BandShape α w g k R 1 z.1 z.2 r (gridTolerance r)

theorem MixedGrid.result (b : MixedGrid α w g k R r n) (a : Profile α w g k P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (h : Candidate g k P) (o : 0 < g) (d : 0 < r) (f : FineEnough r n) (z : ℝ) :
    Result (box (slide P z) R) r := by
  obtain ⟨m,μ,v,t⟩ := f
  have u := trace_unshifted h o q
  have k₀ := b.1.drop a j e q u d
  have l := centers_net r m
  have y : ∀ w ∈ testShapes r n, probExterior (box P R) r w ≤
      exp ((cap r - meshRate r)/2) := by
    intro p hp
    obtain ⟨i,s⟩ := positive_sides (l.1 hp)
    obtain ⟨X,hX⟩ := u.lists i s
    rcases b.2 p hp with t|t
    · exact prob_test u (l.1 hp) k₀ hX (t.above a j e q i s hX)
    · have b₀ : gridTolerance r = exp ((cap r - meshRate r)/2) := by
        unfold gridTolerance gridRate meshRate
        congr 1
        ring
      exact (prob_tail hX r).trans ((t.population a j e q i s one_pos hX).trans_eq b₀)
  have w₀ : startTest (box (slide P z) R) r 1 μ := by
    rw [shift_box]
    exact net_start u d v (cap_nn r) k₀ t l y _
  have g₀ := actual_trace o h q z
  exact (eventual_rank g₀ d v w₀).result g₀

theorem actual_mixed (l : ℕ) (d : 0 < r) :
    ∃ (α : ℕ → ℝ) (n : ℕ), (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R x y : ℝ, Nonempty (Tower α (truePrice α 1 l) 1 l R x y)) ∧
      FineEnough r n ∧ ∀ R : ℝ, 0 < R → MixedGrid α (truePrice α 1 l) 1 l R r n →
      ThermalBound.Scalar l r ∧ InfiniteBox.Constructed l ∧ Padding.Spectral l := by
  obtain ⟨P,α,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  obtain ⟨m,f⟩ := fine_enough d
  refine ⟨α,m,j,e,t,f,fun _ q b => ?_⟩
  have s := ThermalBound.scalar_of_rank h q (b.result a j e q h one_pos d f _)
  exact ⟨s,InfiniteBox.construct s,Padding.spectral s⟩

#print axioms ScoreShape.above
#print axioms MixedGrid.result
#print axioms actual_mixed

end YMCS.Five.Exterior.Slab.Integrated
