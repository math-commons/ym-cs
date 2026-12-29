import FourStripTrace
import InertiaBasis

/-!
# At most one stationary clover dimension per unit of thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

def diagonal (m : ℕ) : Grid m := fun i j => if j=i then 1 else 0

lemma diagonal_read (m : ℕ) : (∑ i, diagonal m i i).re = (m:ℝ) := by simp [diagonal]

lemma diagonal_match (m : ℕ) : CrossTrace.matchSum (diagonal m) (diagonal m) = (m:ℝ) := by
  simp [CrossTrace.matchSum,diagonal]

variable [CompleteSpace E]

lemma select_basis (h : LinearIndependent ℂ (fun i => vacuumPart A (φ (W i)))) :
    ∃ M, simple M (projected A φ W) = diagonal m := by
  let V (i) := vacuumPart A (φ (W i))
  let B := Submodule.span ℂ (Set.range V)
  have q : Module.finrank ℂ B = m := (finrank_span_eq_card h).trans (Fintype.card_fin _)
  haveI : FiniteDimensional ℂ B := FiniteDimensional.span_of_finite ℂ (Set.finite_range V)
  let w := (stdOrthonormalBasis ℂ B).reindex (finCongr q)
  have g (i) : ∃ u : Fin m → ℂ, linear u V = (w i : E) := by
    obtain ⟨u,p⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (w i).property
    exact ⟨u,p⟩
  choose M e using g
  have a : Orthonormal ℂ (fun i => linear (M i) V) := by
    simp_rw [e]
    exact ⟨fun i => w.orthonormal.1 i,fun {_ _} b => w.orthonormal.2 b⟩
  refine ⟨M,?_⟩
  funext i j
  exact (inner_linear V V (M i) (M j)).symm.trans (orthonormal_iff_ite.mp a j i)

theorem sharp_count (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ) : Module.finrank ℂ (fixedSpace A) ≤ d := by
  let m := Module.finrank ℂ (fixedSpace A)
  obtain ⟨W,h⟩ := Inertia.selection g (show m ≤ Module.finrank ℂ (fixedSpace A) from le_rfl)
  obtain ⟨M,j⟩ := select_basis h
  have w := trace_bound f a b v g W M
  rw [massRead,j,diagonal_read,diagonal_match,sq] at w
  by_cases k : 0 < m
  · exact_mod_cast (mul_le_mul_iff_left₀ (show (0:ℝ) < m by positivity)).mp w
  exact (Nat.eq_zero_of_not_pos k).le.trans (Nat.zero_le _)

theorem dimension (p : Scalar l r) (g : Theory l A φ) :
    FiniteDimensional ℂ (fixedSpace A) ∧
      1 ≤ Module.finrank ℂ (fixedSpace A) ∧ Module.finrank ℂ (fixedSpace A) ≤ r := by
  obtain ⟨h,w,_⟩ := g.vacuum_dimension p
  obtain ⟨_,_,_,_,f,b,k,v,a⟩ := p
  exact ⟨h,w,(sharp_count f a b v g).trans k⟩

#print axioms diagonal_read
#print axioms diagonal_match
#print axioms select_basis
#print axioms sharp_count
#print axioms dimension

end YMCS.Marked.InfiniteBox.FourStrip
