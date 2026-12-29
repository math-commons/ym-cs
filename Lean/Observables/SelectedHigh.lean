import SelectedPair

/-!
# Divergent aligned pairs give arbitrarily high energies after any sector selection
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Selected
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

variable [CompleteSpace E]
open Choice (Probability character mixture reflection)
open CommonTime (Gap excited Active)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

variable {q : Fin n → ℝ} {u₀ v₀ : Fin n → ℂ} {x₀ y₀ : E} {t₀ : ℝ≥0}

variable (h : Model l r n F ψ R₀)

open SpectralPair (deviation Essential)
variable {α : ℝ}

open Space (travel flat Action)
variable {U₀ : Period → E →L[ℂ] E} {γ₀ : ι → Period}

open FiniteRead.Fusion (normalPair Aligned High)
open FiniteRead.Fusion.Free (Span FreeLocal)
open FiniteRead.Fusion.Strong (word fusion)
variable {G₀ : ι → Plan m} {D₁ : ι → ℝ} {c₁ : Span} {ξ : ℂ} {q₁ : ι → Fin n → ℝ}

open Elementary (upright clock_two)
variable {W₀ : ι → Plan 2} {label : Label} {τ₀ : ℝ} {b₀ : Period}

theorem Model.diverges (a : ∀ i, Probability (q₁ i)) (v : FreeLocal J l c₁ G₀ D₁ ξ) :
    Tendsto (fun i => ‖Choice.mixture h.S (q₁ i) (word (G₀ i))‖) J atTop := by
  have p := norm_pos_iff.mpr v.live
  refine tendsto_atTop.2 fun B => ?_
  have e := v.small.mul_const B
  rw [zero_mul] at e
  filter_upwards [v.room,e.eventually_lt (h.uniform_fusion a v).norm p] with i q t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.2.2] at t
  exact (lt_of_mul_lt_mul_left t q.2.2.le).le

lemma Model.large [J.NeBot] (a : Probability q) (v : FreeLocal J l c₁ W₀ D₁ ξ)
    (b : Aligned W₀ label J) (B : ℝ) : ∃ t, ∃ c : 0 < t, B < ‖h.single q label c‖ := by
  obtain ⟨i,⟨t,c,u,e⟩,y,z⟩ := (b.and (v.room.and
    ((h.diverges (q₁:=fun _ => q) (fun _ => a) v).eventually (eventually_gt_atTop (B^2))))).exists
  have k := FiniteRead.Fusion.Strong.upper y.1
  rw [e] at k z
  rw [h.pair_norm a c _ _ k] at z
  exact ⟨t,c,lt_of_not_ge fun r => z.not_ge (pow_le_pow_left₀ (norm_nonneg _) r 2)⟩

lemma Model.after (q : Fin n → ℝ) (p : Label) (c : 0 < τ₀) {t : ℝ≥0} (u : 0 < t) :
    ‖(h.flow q).T t (h.single q p c)‖ ≤ ‖h.single q p (show 0 < (t:ℝ) from u)‖ := by
  rw [Model.single,h.intertwine,FiniteRead.Fusion.exchange h.theory p c u,← h.intertwine]
  exact (h.flow q).contract _ _

theorem Model.high [J.NeBot] (a : Probability q) (v : FreeLocal J l c₁ W₀ D₁ ξ)
    (b : Aligned W₀ label J) : High (h.flow q) := by
  intro t y ε p
  let A := ‖h.single q label (show 0 < ((1:ℝ≥0):ℝ) from one_pos)‖
  let B := 2*‖h.single q label (show 0 < (t:ℝ) from y)‖
  obtain ⟨τ,c,k⟩ := h.large a v b (A + B/ε)
  let x := h.single q label c
  refine FiniteRead.Fusion.small_vector (CommonTime.delta_excited (h.flow q) x) p ?_
  have i : ‖(h.flow q).T 1 x‖ ≤ A := h.after q label c one_pos
  have d := norm_sub_norm_le x ((h.flow q).T 1 x)
  have w : B/ε < ‖CommonTime.delta (h.flow q) x‖ := by
    unfold CommonTime.delta
    change A+B/ε < ‖x‖ at k
    linarith only [i,d,k]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ p).mp w)
  rw [← CommonTime.commute,CommonTime.delta]
  have m := h.after q label c y
  exact (norm_sub_le _ _).trans ((add_le_add m (((h.flow q).contract _ _).trans m)).trans_eq
    (two_mul _).symm)

#print axioms Model.diverges
#print axioms Model.large
#print axioms Model.after
#print axioms Model.high

end YMCS.Marked.InfiniteBox.Selected
