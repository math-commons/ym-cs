import CutDrop

/-!
# A test entirely on calibrated positive panels for any fixed rank ceiling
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

variable {n : ℕ}

def meshRate (r : ℕ) := cap r + overhead r + 1

def FineEnough (r n : ℕ) :=
  0 < n ∧ ∃ μ : ℝ, 0 < μ ∧ Budget r (cap r) (meshRate r) μ (spacing r n)

theorem fine_enough (j : 0 < r) : ∃ n, FineEnough r n := by
  obtain ⟨μ,p,n,u,b⟩ := budget_possible j (cap_nn r) (lt_add_one (cap r + overhead r))
  exact ⟨n,u,μ,p,b⟩

def BandGrid (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (r n : ℕ) :=
  Anchors α w g k R r ∧
    ∀ z ∈ testShapes r n, BandShape α w g k R 1 z.1 z.2 r (gridTolerance r)

theorem BandGrid.result (b : BandGrid α w g k R r n) (a : Profile α w g k P)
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
    have g₀ := (b.2 p hp).population a j e q i s one_pos hX
    have b₀ : gridTolerance r = exp ((cap r - meshRate r)/2) := by
      unfold gridTolerance gridRate meshRate
      congr 1
      ring
    exact (prob_tail hX r).trans (g₀.trans_eq b₀)
  have w₀ : startTest (box (slide P z) R) r 1 μ := by
    rw [shift_box]
    exact net_start u d v (cap_nn r) k₀ t l y _
  have g₀ := actual_trace o h q z
  exact (eventual_rank g₀ d v w₀).result g₀

theorem BandGrid.scalar (b : BandGrid α w 1 l R r n) (a : Profile α w 1 l P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (h : Candidate 1 l P) (d : 0 < r) (f : FineEnough r n) :
    ThermalBound.Scalar l r :=
  ThermalBound.scalar_of_rank h q (b.result a j e q h one_pos d f _)

/-- The cutoff family and grid size can be fixed before choosing a
physical scale. All tests concern thermal populations of finite matrices.
The rank ceiling need not be the exact number of surviving states. -/
theorem actual_band (l : ℕ) (d : 0 < r) :
    ∃ (α : ℕ → ℝ) (n : ℕ), (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R x y : ℝ, Nonempty (Tower α (truePrice α 1 l) 1 l R x y)) ∧
      FineEnough r n ∧ ∀ R : ℝ, 0 < R → BandGrid α (truePrice α 1 l) 1 l R r n →
      ThermalBound.Scalar l r ∧ InfiniteBox.Constructed l ∧ Padding.Spectral l := by
  obtain ⟨P,α,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  obtain ⟨m,f⟩ := fine_enough d
  refine ⟨α,m,j,e,t,f,fun _ q b => ?_⟩
  have s := b.scalar a j e q h d f
  exact ⟨s,InfiniteBox.construct s,Padding.spectral s⟩

#print axioms fine_enough
#print axioms BandGrid.result
#print axioms BandGrid.scalar
#print axioms actual_band

end YMCS.Five.Exterior.Slab.Integrated
