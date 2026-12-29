import PacketVolume

/-!
# Arbitrarily high fixed stops on the two regular families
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


structure Allowance (S : LadderScheme l τ k) where
  step : ℕ
  offset : ℝ
  rate : ℝ
  constant : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < rate
  save : rate ≤ reduced l S.rate₀/8
  good : 0 < lo

variable {D₂ : Allowance S₀}

def Offered (D : Allowance S₀) (M : Shape) (u : ℝ × ℕ) :=
  let N := meshSteps l D.step M
  let F := u.1*l.val^D.step
  PacketRoom S₀.setup D.offset S₀.slope D.constant D.rate D.lo 0 N F ∧ F ≤ D.hi ∧
    ∃ (H : Shape) (W : Laws H) (Y : Field N → ℝ) (I J : Laws N),
      Nonempty (Ladder S₀.setup S₀.rate S₀.bound D.offset S₀.slope S₀.rate₀ W (u.2-D.step) F Y I J)

theorem offer_at (e : 1 < l.val) (f : 0 < F) (hc : 0 < c)
    (i : ∀ j, c < periods M F j ∧ periods M F j < 2*c)
    (g : 0 < d) (y : d ≤ reduced l S₀.rate₀/8) (v : c < sizeLimit S₀.volume S₀.slope d)
    (B : ℝ) : ∃ D : Allowance S₀, B ≤ D.lo ∧ D.rate = d*c ∧
      ∀ᶠ u in band F, Offered D M u := by
  obtain ⟨a,h₀,t⟩ := volume_rate hc v
  obtain ⟨A,b,p⟩ := S₀.histories (c/8) (by positivity)
  obtain ⟨L,h⟩ := eventually_atTop.mp p
  have m : (1:ℝ) < l.val := by exact_mod_cast e
  have x := (tendsto_pow_atTop_atTop_of_one_lt m).const_mul_atTop (half_pos f)
  obtain ⟨j,y₁⟩ := (x.eventually (eventually_ge_atTop (max L B))).exists
  obtain ⟨x₁,x₂⟩ := max_le_iff.mp y₁
  let D : Allowance S₀ := ⟨j,A,d*c,S₀.setup.base+A*c^3,F/2*l.val^j,2*F*l.val^j,
    by positivity,t.trans y,by positivity⟩
  refine ⟨D,x₂,rfl,?_⟩
  have tend : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  filter_upwards [tend.eventually (Ioo_mem_nhds (half_lt_self f) (by linarith : F < 2*F))]
    with u p₁
  have l₀ := mul_le_mul_of_nonneg_right p₁.1.le (show 0 ≤ (l.val:ℝ)^j by positivity)
  have l₁ := mul_le_mul_of_nonneg_right p₁.2.le (show 0 ≤ (l.val:ℝ)^j by positivity)
  have o := level_ratios f hc i p₁.1.le p₁.2.le l j
  have z : 0 < u.1*l.val^j := lt_of_lt_of_le D.good l₀
  have r := (div_le_iff₀ (pow_pos z 3)).mpr o.2
  have w := h _ (x₁.trans l₀) _ ⟨o.1,
    o.2.trans (mul_le_mul_of_nonneg_right a (pow_pos z 3).le)⟩ (u.2-j)
  refine ⟨⟨?_,add_le_add_right (mul_le_mul_of_nonneg_left r b) _,?_⟩,l₁,w⟩
  · rw [pow_zero,mul_one]; exact l₀
  · exact (mul_le_mul (le_abs_self _) r (div_nonneg (Forest.count_pos _).le (pow_pos z 3).le)
      (abs_nonneg _)).trans h₀

def Available (S : LadderScheme l τ k) (M : Shape) (A : Locations n) (F ε B : ℝ)
    (D : Allowance S) :=
  B ≤ D.lo ∧ (∃ t : ℝ, 0 < t ∧ ClearAt (periods M F,A) t ∧ D.rate ≤ ε*t) ∧
    ∀ᶠ u in band F, Offered D M u

theorem offers (S : LadderScheme l τ k) (e : 1 < l.val) (n : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∃ b, 0 < b ∧ ∀ (M : Shape) (A : Locations n) (F : ℝ), 0 < F →
      (∀ j, periods M F j < b) → Balanced (periods M F,A) →
      ∀ B : ℝ, ∃ D : Allowance S, Available S M A F ε B D := by
  let d := min (ε*GapContinuation.pitch n/4) (reduced l S.rate₀/8)
  have z := pitch_pos n
  have t := reduced_pos l S.expense
  have g : 0 < d := by unfold d; positivity
  refine ⟨sizeLimit S.volume S.slope d,sizeLimit_pos S.valid g,?_⟩
  rintro M A F f y ⟨c,hc,i,x⟩ B
  obtain ⟨D,u,p,v⟩ := offer_at (S₀:=S) e f hc i g (min_le_right _ _) ((i 0).1.trans (y 0)) B
  refine ⟨D,u,⟨GapContinuation.pitch n*c/4,by positivity,x,?_⟩,v⟩
  rw [p]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hc.le).trans_eq (by ring)

#print axioms offer_at
#print axioms offers

end YMCS.Marked.XJ.Match.Compatible
