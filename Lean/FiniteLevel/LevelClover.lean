import LevelPanel
import SignalSetup
/-!
# Selecting an arbitrarily small clover torus after the physical level is fixed
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
variable {l : ℕ+}


structure Trial (l : ℕ+) (k : ℕ) where
  scheme : LadderScheme l 1 (k:ℤ)
  ref : ReferenceAt scheme.setup
  access : IntervalTests scheme.setup
  ladders : PureLadders scheme.setup scheme.rate scheme.bound scheme.volume scheme.slope scheme.rate₀
  d : ℝ
  free : Free.Span
  pos : 0 < d
  decay : d ≤ reduced l scheme.rate₀ / 8
  small : free.size / 4 < sizeLimit scheme.volume scheme.slope d

theorem Trial.choose :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℕ, ∀ r : ℝ, 0 < r → ∃ t : Trial l k, t.free.size ≤ r := by
  obtain ⟨L,h⟩ := Signal.actual (by norm_num : (0:ℝ)<1)
  refine ⟨L,fun l o v w k r x => ?_⟩
  obtain ⟨S,_,p,q,z⟩ := h l o v w k (fun _ _ => True)
      ⟨1,one_pos,fun _ _ _ => ⟨1,one_pos,fun _ _ _ => trivial⟩⟩
  let d := reduced l S.rate₀ / 8
  have e : 0 < d := div_pos (reduced_pos l S.expense) (by norm_num)
  have f : 0 < sizeLimit S.volume S.slope d := sizeLimit_pos S.valid e
  let c := Free.realSpan (lt_min x f)
  have i : c.size / 4 < sizeLimit S.volume S.slope d := by
    change min r _ / 4 < _
    linarith only [f,min_le_right r (sizeLimit S.volume S.slope d)]
  exact ⟨⟨S,p,q,z,d,c,e,le_rfl,i⟩,min_le_left _ _⟩

def Trial.sees (t : Trial l k) :=
  ∃ K : ℝ, 2 ≤ K ∧ Signal.Checks t.scheme t.d K t.free

theorem Trial.gap {B : Schedule} (h : Signal.Thermal B k (2*k))
    (i : 0 < k) (m : 2 ≤ l.val) (t : Trial l k) (v : t.sees) :
    GapAt k (2*k) := by
  obtain ⟨_,b,y⟩ := v
  exact h.level i m t.ladders t.pos t.decay b t.small y

#print axioms Trial.choose
#print axioms Trial.gap

end YMCS.Level
