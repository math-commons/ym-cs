import ClassRoute

/-!
# Only stationary interval estimates remain in the continuum criterion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

open YMCS.Torus.Vacuum.Slice (Form Modes)
open YMCS.Torus.Vacuum.Slice.Continuation
open Forest.Repeated
variable {ε : ℝ} {Y₁ : Field (Cells.fine l M)} {D₃ : Field (Cells.fine l M) → ℝ}
    {T₃ : Form (Slice.bare l M τ D₃ Y₀ Y₁)} {U₁ : Comparison.Window l M}

variable {A₁ P₁ : Field (Cells.fine l M) → ℝ}
    {B₁ : Branch l M β τ A₁} {E₁ : Branch l M β τ P₁} {hε : 0 ≤ heat τ ε}
    {u₁ : Slice.AngleSlot M → ℝ}

variable {ι 𝒜 : Type} [Fintype ι] [LinearOrder ι] [Countable 𝒜]
    {V₀ : Vertices.Input ι 𝒜 Colour.Triple ℂ}
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin n)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin n → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin n} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin n → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin n → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

variable {q₅ : Fin n → Site M} {w₁ : Fin n → ℝ}
variable {L₅ : TwoFields.LiftRows l M (AngleSlot M)}

variable {z z₁ : Fin n → ℂ} {T₀ T₁ : ℝ} {ψ₁ : Fin n → Field M → ℂ}

variable {K : ℝ} {V₅ : Set (View n M)} {C₅ : Field M → Field (Cells.fine l M)}

variable {D₂ : Allowance S₀} {t₀ : ℝ} {h₀ : ℕ}

variable {i₀ j₀ : Fin n} {T₅ : Field N → Field M} {m₀ d₀ : ℕ}

variable {V₆ : Set (View n N)} {C₆ : ℝ}


lemma Levels.pass (v : Levels S₀.setup M A u D₂.step B C a D₂.hi D₂.rate)
    (o : Offered D₂ M u) (h : D₂.step ≤ j) (e : j < u.2)
    (P : Fin n → Label) :
    ClassicalPass D₂ (firstPrice C D₂.hi D₂.step) B M A P u j := by
  obtain ⟨H,W,Y,I,J,⟨path⟩⟩ := o.2.2
  refine ⟨H,W,Y,I,J,path,fun r => ⟨address _ A,?_⟩⟩
  exact v.route path (first_index _ _ _ _) rfl rfl (by omega) (by omega) e P r

def IntervalTests (p : Setup l τ k) :=
  ∃ B C a : ℝ, 1 ≤ B ∧ 8 ≤ C ∧ 0 < a ∧ ArcDecay p B a ∧ ArcRead p C a

theorem IntervalTests.stationary (e : IntervalTests S₀.setup) : StationaryTests S₀ := by
  obtain ⟨B,C,a,b,y,z,d,x⟩ := e
  intro n h P
  have r := Slice.rate_pos S₀.setup.s₂
  refine ⟨rateOut S₀.setup.s₂/32,1,by positivity,one_pos,?_⟩
  intro M c F g sz A sep sl
  obtain ⟨t,ht,ct⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((clear_eventually sep).filter_mono nhdsWithin_le_nhds)).exists
  let q := max a (startingFloor S₀.setup n B)
  refine ⟨max (32/t) (max 1 q),?_⟩
  intro D v
  obtain ⟨s,u⟩ := max_le_iff.mp v.1
  have space := grid_space g ht ct (D₂:=D) ⟨s,v.2⟩
  haveI : (band F).NeBot := by unfold band; infer_instance
  have tall : 1 ≤ D.hi := by
    obtain ⟨w,w₀⟩ := v.2.2.exists
    have lo : D.lo ≤ w.1*l.val^D.step := by simpa using w₀.1.floor
    exact ((max_le_iff.mp u).1.trans lo).trans w₀.2.1
  have rate : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  refine ⟨firstPrice C D.hi D.step,B,D.step,?_,b,?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ tall))
      (one_le_pow₀ (by norm_num))
  filter_upwards [space,v.2.2,rate.eventually (lt_mem_nhds g)] with w t₁ o p j a₁ a₂
  have lo : D.lo ≤ w.1*l.val^D.step := by simpa using o.1.floor
  have good : Levels S₀.setup M A w D.step B C a D.hi D.rate :=
    ⟨d,x,z,y,p,(max_le_iff.mp u).2.trans lo,o.2.1,t₁⟩
  exact good.pass o a₁ a₂ P

theorem arc_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∃ (S : LadderScheme l τ k.natAbs) (T : LadderScheme m τ k.natAbs),
      IntervalTests S.setup → IntervalTests T.setup →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := stationary_construction ht
  refine ⟨L,?_⟩
  intro l m o t a b e f r k
  obtain ⟨S,T,g⟩ := u l m o t a b e f r k
  exact ⟨S,T,fun c d => g c.stationary d.stationary⟩

#print axioms Levels.pass
#print axioms IntervalTests.stationary
#print axioms arc_construction

end YMCS.Marked.XJ.Match.Compatible
