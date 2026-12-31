import ParitySourceScheme
import AngleLimit
import FluxLimit
/-!
# Choosing the signed ladders with fourth-power decay

Keep the stronger intermediate conclusion of the construction in
`Signal.actual` before it is weakened to the interval tests. Both
estimates use the same choice of blocking and analytic setup.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Signal

open YMCS
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Descent YMCS.Descent.First

theorem actual_fourth {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ P : ℝ → ℝ → Prop, NearZero P →
        ∃ S : LadderScheme l τ k, P S.setup.s₂.r S.setup.t ∧
          (∃ B a, 1 ≤ B ∧ 0 < a ∧ Fourth S.setup B a) ∧
          SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀ := by
  obtain ⟨L₀,g⟩ := joint_sources ht
  obtain ⟨Z,L,z,h⟩ := Stokes.full_interpolation ht (Flux.uniform_links ht)
  obtain ⟨A,u⟩ := Centre.uniform_centres ht
  obtain ⟨μ,D,r,b,test⟩ := first_difference ht
  refine ⟨max (max L₀ (max L A)) (max ((3*Real.exp 3*D)^2)
    (max (chartFee Z) ((2*First.reserve (chartFee Z)^5)^2))),?_⟩
  intro l o m e k P a
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨g₀,i⟩ := max_lt_iff.mp i
  obtain ⟨h₀,u₀⟩ := max_lt_iff.mp i
  obtain ⟨d,j⟩ := max_lt_iff.mp j
  obtain ⟨f,v⟩ := max_lt_iff.mp j
  obtain ⟨ν,w,t⟩ := h l o m h₀
  have c := Stokes.uniform_charts (Chart.uniform_germs ht) l Z ν o m z w f.le
    (u l o (by omega) u₀)
  obtain ⟨S,⟨ok,y,q,x₀,y₀⟩,_,pp⟩ := g l o m g₀ k _
    (NearZero.both a (NearZero.both (NearZero.both (choose_rate w) c)
      (NearZero.both (choose_rate r) (NearZero.both chart_choice (narrow_choice l)))))
  refine ⟨S,ok,?_,pp⟩
  have req := local_required z v.le m t S.setup y
  have row := (apply_steps (ready S.setup b q d (test l o (by omega))) req).rows x₀ y₀
  have ints := row.intervals (by omega)
  obtain ⟨C,_,a,c,f,u,_⟩ := ints.orbit (by omega) y₀
  exact ⟨_,a,le_max_left _ _,f,LinkBounds.fourth u c⟩

#print axioms actual_fourth

end YMCS.Signal
