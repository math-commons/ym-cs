import ElementaryMarked

/-!
# Shared signed cutoff witnesses for both two-point tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ}
open FiniteRead (placedPair validPair Sized threshold octet)
variable {H₀ K₀ σ ε ν : ℝ} {j₀ : Bool} {N₀ : Plan 2} {E₀ : Mesh 1 → ℝ}

def rawSignal (l n : ℕ) (j : Bool) (w : Mesh 1) :=
  contrast j (observation l (nearPair j) n n n {base} w) (observation l (farPair j) n n n {base} w)

def Measured (l n : ℕ) (α : ℝ) (E : Mesh 1 → ℝ) (σ : ℝ) :=
  ∃ (j : Bool) (H K γ : ℝ), Room (nearPair j) n ∧ Room (farPair j) n ∧
    0 ≤ H ∧ 0 ≤ K ∧ 0 < γ ∧ ∃ᶠ w in BoxControl.fine,
      E w ≤ σ ∧
      ‖observation l (nearPair j) n n n univ w‖ + γ ≤ H^8 ∧
      ‖observation l (farPair j) n n n univ w‖ + γ ≤ K^8 ∧
      cost j α H K + γ ≤ rawSignal l n j w

lemma raw_limit (l : ℕ) (u : Room (nearPair j₀) n) (v : Room (farPair j₀) n) :
    Tendsto (rawSignal l n j₀) BoxControl.fine (𝓝 (finiteSignal l n j₀)) :=
  contrast_limit _ (view_limit l (inside (near_valid j₀) u u u) u.1 u.1 u.1)
    (view_limit l (inside (far_valid j₀) v v v) v.1 v.1 v.1)

theorem Measured.pass (g : Measured l n α E₀ σ) (h : Tendsto E₀ BoxControl.fine (𝓝 ε)) :
    ε ≤ σ ∧ Found l n α := by
  obtain ⟨j,H,K,γ,a,b,c,d,e,w⟩ := g
  have u := le_of_tendsto_of_frequently ((FiniteRead.octet_limit l (near_valid j) a).norm.add_const γ)
    (w.mono fun _ z => z.2.1)
  have v := le_of_tendsto_of_frequently ((FiniteRead.octet_limit l (far_valid j) b).norm.add_const γ)
    (w.mono fun _ z => z.2.2.1)
  have f := ge_of_tendsto_of_frequently (raw_limit l a b) (w.mono fun _ z => z.2.2.2)
  exact ⟨le_of_tendsto_of_frequently h (w.mono fun _ z => z.1),j,H,K,
    ⟨a,c,(lt_add_of_pos_right _ e).trans_le u⟩,⟨b,d,(lt_add_of_pos_right _ e).trans_le v⟩,
    (lt_add_of_pos_right _ e).trans_le f⟩

theorem Found.measured (h : Found l n α) (v : Tendsto E₀ BoxControl.fine (𝓝 ε)) (q : ε < σ) :
    Measured l n α E₀ σ := by
  haveI := BoxControl.fine_live
  obtain ⟨j,H,K,a,b,e⟩ := h
  let U := ‖octet l (nearPair j) n‖
  let V := ‖octet l (farPair j) n‖
  let z := cost j α H K
  let w := finiteSignal l n j
  let δ := min (min (H^8-U) (K^8-V)) (w-z)
  have y : 0 < δ := lt_min (lt_min (sub_pos.mpr a.2.2) (sub_pos.mpr b.2.2)) (sub_pos.mpr e)
  let γ := δ/2
  obtain ⟨i,c⟩ := lt_min_iff.mp (show γ < min (min (H^8-U) (K^8-V)) (w-z) from half_lt_self y)
  obtain ⟨r,t⟩ := lt_min_iff.mp i
  have C := (FiniteRead.octet_limit l (near_valid j) a.1).norm.add_const γ
  have D := (FiniteRead.octet_limit l (far_valid j) b.1).norm.add_const γ
  refine ⟨j,H,K,γ,a.1,b.1,a.2.1,b.2.1,half_pos y,Eventually.frequently ?_⟩
  filter_upwards [v.eventually (gt_mem_nhds q),
    C.eventually (gt_mem_nhds (show U+γ < H^8 by linarith only [r])),
    D.eventually (gt_mem_nhds (show V+γ < K^8 by linarith only [t])),
    (raw_limit l a.1 b.1).eventually (lt_mem_nhds (show z+γ < w by linarith only [c]))]
    with x w' u' v' b'
  exact ⟨w'.le,u'.le,v'.le,b'.le⟩

#print axioms raw_limit
#print axioms Measured.pass
#print axioms Found.measured

end YMCS.Marked.InfiniteBox.Elementary
