import MovingNear

/-!
# Uniform approximation for all separated placements on a compact set
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}

theorem Neighborhoods.compact (h : Neighborhoods l μ) (p : Fin m → Label)
    (c : IsCompact U) (s : ∀ y ∈ U, Function.Injective y) :
    ∃ H : ℝ, 0 ≤ H ∧ UniformViews l p U μ H := by
  choose V C b using fun y : U => h p y.val (s y y.property)
  obtain ⟨t,g⟩ := c.elim_finite_subcover V (fun y => (b y).1)
    (fun y a => Set.mem_iUnion.mpr ⟨⟨y,a⟩,(b ⟨y,a⟩).2.1⟩)
  refine ⟨∑ y ∈ t, C y,sum_nonneg fun i _ => (b i).2.2.1,fun M => ?_⟩
  have a := eventually_all_finset t |>.mpr (fun i _ => (b i).2.2.2 M)
  filter_upwards [a] with n q
  intro y hy L w
  obtain ⟨i,hi,z⟩ := Set.mem_iUnion₂.mp (g hy)
  obtain ⟨d,e⟩ := q i hi y z L w
  exact ⟨d,e.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=C) (fun i _ => (b i).2.2.1) hi) (by positivity))⟩

theorem compact_boxes (s : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {m : ℕ} (p : Fin m → Label) (U : Set (Locations m)),
      IsCompact U → (∀ y ∈ U, Function.Injective y) →
      ∃ H : ℝ, 0 ≤ H ∧ UniformViews l p U μ H := by
  obtain ⟨μ,v,h⟩ := neighborhoods s
  exact ⟨μ,v,fun p _ c a => h.compact p c a⟩

theorem UniformViews.exhaust (a : UniformViews l p U μ H) (v : 0 < μ)
    (c : Comparable φ D₀) :
    ∀ ε > 0, ∀ᶠ i in φ, ∀ y ∈ U, Clear ⟨p,y⟩ (D₀ i) ∧
      dist (physical l ⟨p,y⟩ (D₀ i)) (plane l ⟨p,y⟩) < ε := by
  obtain ⟨S,M,k,t,q⟩ := c
  have z : Tendsto (fun j => ⌊S j/2⌋₊) φ atTop :=
    tendsto_nat_floor_atTop.comp (t.atTop_div_const two_pos)
  have e := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos v))).const_mul H).comp z
  rw [mul_zero] at e
  intro ε x
  filter_upwards [scale_range t k q,z.eventually (a (4*M)),e.eventually (gt_mem_nhds x)]
    with i d b u
  intro y h
  obtain ⟨f,g⟩ := b y h _ d
  exact ⟨f,g.trans_lt u⟩

#print axioms Neighborhoods.compact
#print axioms compact_boxes
#print axioms UniformViews.exhaust

end YMCS.Marked.InfiniteBox
