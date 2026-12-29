import SchurUnique
import WilsonOrbit

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! Chained tree minimizers. We permit any representative with the
same fine curl at every separate step. Thus the proof also works for
a smoothing rotation whose linear part is a gradient. -/

structure Stage (M : Shape) where
  beta : ℝ
  C : Cov M
  hist : History M beta C
  u : Angle M

namespace Stage

def modes (x : Stage M) := normalized x.beta x.u

def forceAt (x : Stage M) := current x.C x.modes

def advance (l : ℕ+) (x : Stage (fine l M)) (a : Angle M) {τ : ℝ} (ht : 0 < τ) :
    Stage M := ⟨x.beta/l.val,step l M τ x.C,.advance x.hist ht,a⟩

theorem transverse (x : Stage M) : Horizontal x.forceAt :=
  horizontal (history x.hist).2.1 x.modes

theorem one (x : Stage (fine l M)) (v : Angle M) {τ : ℝ} (ht : 0 < τ)
    {u : Angle (fine l M)}
    (e : block x.beta τ x.C v u = value (x.beta/l.val) (step l M τ x.C) v)
    (g : curl (Prediction.d _) x.u = curl (Prediction.d _) u) :
    x.forceAt = pull l (advance l x v ht).forceAt := by
  obtain ⟨hb,hc,_⟩ := history x.hist
  rw [physical hb ht] at e
  rw [forceAt,modes,same_faces hc x.beta g]
  exact ((equality ht hc x.beta _ u).mp e).1

theorem witness (x : Stage (fine l M)) (v : Angle M) {τ : ℝ} (ht : 0 < τ)
    (hv : RealField v) :
    ∃! u, RealField u ∧ (grid l M).slice u ∧
      block x.beta τ x.C v u = value (x.beta/l.val) (step l M τ x.C) v := by
  obtain ⟨u,hu,su,eu⟩ := (real_minimum x.hist ht hv).1
  refine ⟨u,⟨hu,su,eu⟩,?_⟩
  rintro w ⟨_,sw,ew⟩
  obtain ⟨hb,hc,_⟩ := history x.hist
  rw [physical hb ht] at eu ew
  exact unique hb ht hc sw su ew eu

end Stage

inductive Interval : {N M : Shape} → ℕ+ → Stage N → Stage M → Prop where
  | empty {N : Shape} (x : Stage N) : Interval 1 x x
  | snoc {l n : ℕ+} {N M : Shape} {x : Stage N} {y : Stage (fine l M)}
      (before : Interval n x y) (v : Angle M) {τ : ℝ} (ht : 0 < τ)
      {u : Angle (fine l M)} (onTree : (grid l M).slice u)
      (min : block y.beta τ y.C v u = value (y.beta/l.val) (step l M τ y.C) v)
      (g : curl (Prediction.d _) y.u = curl (Prediction.d _) u) :
      Interval (n*l) x (Stage.advance l y v ht)

namespace Interval
variable {n : ℕ+} {N : Shape} {x : Stage N} {y : Stage M}

theorem product (r : Interval n x y) :
    x.beta = n.val * y.beta ∧ ∃ s : Stretch n N M, ∀ p i,
      x.forceAt p i = conj (Stretch.amplitude n p i) * y.forceAt (s.down p) i := by
  induction r with
  | empty x =>
    refine ⟨by simp,Stretch.id _,fun p i => ?_⟩
    simp [Stretch.amplitude_one,Stretch.id]
  | @snoc l n N M x y _ v τ ht u _ e g ih =>
    obtain ⟨b,s,h⟩ := ih
    refine ⟨?_,s.comp (Stretch.fixed l M),?_⟩
    · rw [b,PNat.mul_coe,Nat.cast_mul]
      change _ = _ * (y.beta/l.val)
      have pos : (l.val:ℝ) ≠ 0 := by exact_mod_cast l.property.ne'
      field_simp
    · intro p i
      rw [h,y.one v ht e g,pull,← s.amp_mul,Stretch.amplitude_eq,map_mul,mul_assoc]
      rfl

theorem mode (r : Interval n x y) :
    ∃ s : Stretch n N M, ∀ p i j,
      normalized x.beta (fun z _ => curl (Prediction.d N) x.u z i j) p i =
      wedge (k p) (fun d => x.C p d *
        (conj (Stretch.amplitude n p d) * y.forceAt (s.down p) d)) i j := by
  obtain ⟨s,h⟩ := r.product.2
  refine ⟨s,fun p i j => ?_⟩
  rw [normalized_curl]
  change wedge (k p) (x.modes p) i j = _
  by_cases hp : p = 0
  · subst p
    simp [wedge,zero_k]
  have eq (d) : (x.C p d:ℂ) * (conj (Stretch.amplitude n p d) * y.forceAt (s.down p) d) =
      x.modes p d - shift x.C x.modes p * k p d := by
    rw [← h,Stage.forceAt,current_eq (history x.hist).2.1 x.modes hp]
  simp only [wedge,eq]
  ring

/-- The stationary curl formula used by the strip estimate on an
actual aligned pair of tori. No exception for the zero output mode. -/
theorem curl_response {x : Stage (fine n M)} (r : Interval n x y)
    (p : Mode (fine n M)) (i j : Axis) :
    normalized x.beta (fun z _ => curl (Prediction.d _) x.u z i j) p i =
      wedge (k p) (fun d => x.C p d *
        (conj (symbol n M p d) * y.forceAt (foldMode n M p) d)) i j := by
  obtain ⟨s,h⟩ := r.mode
  rw [h,Stretch.eq_fixed s]
  simp only [Stretch.fixed,Stretch.amplitude_eq]

end Interval

end
end YMCS.Torus.Schur
