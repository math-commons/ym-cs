import FourStripDimension
import InertiaFinite
import EnergyPowers

/-!
# Two translates detect gap failure at every finite thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia.Offset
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

variable [CompleteSpace E]

lemma difference (s : Scalar l r) (h : Action φ U) (g : Theory l A φ) (u : Period) (x : E) :
    excited A (U u x - x) := by
  intro y b
  have w := h.inner g.products u y x
  rw [stationary s h g y b] at w
  rw [_root_.inner_sub_right,w,sub_self]

lemma projection (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (u : Period) (x : StateWord) :
    vacuumPart A (φ (travel x u)) = vacuumPart A (φ x) := by
  rw [← h.2,← sub_eq_zero,← map_sub,vac_null (difference s h g u (φ x))]

theorem one_more (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    Witness l (r+1) μ ↔ ¬ Gap A μ :=
  index_bound s g v (Nat.lt_succ_of_le (FourStrip.dimension s g).2.2)

theorem two (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) (p : 1 < m) :
    OneRow l m μ ↔ ¬ Gap A μ := by
  refine ⟨fun ⟨w,n,b⟩ q => ?_,fun e => (all_rows s g v e).one m⟩
  obtain ⟨U,h⟩ := action g.products
  haveI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using p)
  obtain ⟨i,j,t⟩ := exists_pair_ne (Fin m)
  apply t
  apply (b.independent g q).injective
  exact (projection s h g (offsetAt n i) (word w)).trans
    (projection s h g (offsetAt n j) (word w)).symm

theorem bare_two [J.NeBot] (q : TracksPlane l J B₀) (s : Scalar l r)
    (g : Theory l A φ) (v : 0 < μ) (p : 1 < m) :
    RowAt l m μ J B₀ ↔ ¬ Gap A μ :=
  (bare_row q).trans (two s g v p)

theorem bare_more [J.NeBot] (q : TracksPlane l J B₀) (s : Scalar l r)
    (g : Theory l A φ) (v : 0 < μ) :
    CountAt l (r+1) μ J B₀ ↔ ¬ Gap A μ :=
  (bare_iff q).trans (one_more s g v)

omit [CompleteSpace E] in
theorem bare_mass [J.NeBot] (q : TracksPlane l J B₀) (s : Scalar l r)
    (a : Survives l) (v : 0 < μ) (p : 1 < m) :
    RowAt l m μ J B₀ ↔ Mass.gap l < μ := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [bare_two q s g v p,g.gap μ v,threshold s a,not_le]

#print axioms difference
#print axioms projection
#print axioms one_more
#print axioms two
#print axioms bare_two
#print axioms bare_more
#print axioms bare_mass

end YMCS.Marked.InfiniteBox.Inertia.Offset
