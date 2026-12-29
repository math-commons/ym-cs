import DiagonalAccuracy

/-!
# A decreasing choice of cutoff works for all finite products at any prescribed accuracy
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
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}
variable {δ η : ℕ → ℝ}

structure FineEnough (l : ℕ) (η δ : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < δ n
  down : Antitone δ
  small : ∀ n, δ n ≤ exp (-(n:ℝ))
  test : ∀ n m, m ≤ n → MarkTolerance l m n (η n) (δ n)

theorem choose_spacing (l : ℕ) (h : ∀ n, 0 < η n) : ∃ δ, FineEnough l η δ := by
  choose a b t q using fun n => diagonal_tolerance l n (h n)
  have r (n : ℕ) : n ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_self n)
  let δ := fun n => (range (n+1)).inf' ⟨n,r n⟩ a
  have y (n) : δ n ≤ a n := inf'_le a (r n)
  refine ⟨δ,fun n => (lt_inf'_iff _).mpr fun i _ => b i,?_,fun n => (y n).trans (t n),?_⟩
  · intro i j v
    exact le_inf' _ a fun k w => inf'_le a (range_mono (Nat.succ_le_succ v) w)
  exact fun n m e p o u => q n m e p o (u.trans (y n))

lemma FineEnough.shrinks (h : FineEnough l η δ) : Tendsto δ atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall h.pos⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (fun i => (h.pos i).le) h.small

def indexBox (L : Period) : ℕ := ⌈‖L‖⌉₊

lemma bounded_index (L : Period) (i : Axis) : L i ≤ indexBox L :=
  (le_abs_self _).trans ((norm_le_pi_norm L i).trans (Nat.le_ceil _))

def Escape (φ : Filter ι) (D₀ : ι → Period) :=
  ∀ i, Tendsto (fun j => D₀ j i) φ atTop

lemma Escape.index (h : Escape φ D₀) :
    Tendsto (fun i => indexBox (D₀ i)) φ atTop :=
  tendsto_nat_ceil_atTop.comp
    (tendsto_atTop_mono (fun i => (le_abs_self _).trans (norm_le_pi_norm (D₀ i) 0)) (h 0))

lemma Comparable.escape (q : Comparable φ D₀) : Escape φ D₀ := by
  obtain ⟨_,_,_,t,u⟩ := q
  exact fun i => tendsto_atTop_mono' _ (u.mono fun _ b => (b i).1) t

#print axioms choose_spacing
#print axioms FineEnough.shrinks
#print axioms bounded_index
#print axioms Escape.index
#print axioms Comparable.escape

end YMCS.Marked.InfiniteBox
