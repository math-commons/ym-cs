import WindowOrbit
import DisplacementBall
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Window

def balls (l : ℕ+) (M : Shape) (r : ℝ) : Set (Modes l M) :=
  {X | ∀ i, ‖X i‖ ≤ r}

theorem compact_balls (l : ℕ+) (M : Shape) (r : ℝ) : IsCompact (balls l M r) := by
  have e : balls l M r =
      {X : Modes l M | ∀ i, X i ∈ Metric.closedBall (0 : Colour.Triple) r} := by
    ext X
    simp [balls]
  rw [e]
  exact isCompact_pi_infinite fun _ => isCompact_closedBall _ _

lemma turn_balls (g : Frames M) {r : ℝ} {X : Modes l M} (h : X ∈ balls l M r) :
    (fun i => high l M g i (X i)) ∈ balls l M r :=
  fun i => ((high l M g i).norm_map (X i)).trans_le (h i)

abbrev Sweep (l : ℕ+) (M : Shape) := Field M → Modes l M → Field (fine l M)

structure Chart (Q : Set (Field M)) (r : ℝ) (R : Sweep l M) : Prop where
  compact : IsCompact Q
  cont : ContinuousOn (Function.uncurry R) (Q ×ˢ balls l M r)
  tree : ∀ V ∈ Q, ∀ X ∈ balls l M r, OnTree l M (R V X)
  overlap : ∀ (g : Frames M) V, V ∈ Q → rotate g V ∈ Q → ∀ X ∈ balls l M r,
    R (rotate g V) (fun i => high l M g i (X i)) = rotate (expand l M g) (R V X)

namespace Chart
variable {Q : Set (Field M)} {r : ℝ} {R : Sweep l M} (C : Chart Q r R)

def graph (Q : Set (Field M)) (r : ℝ) (R : Sweep l M) :=
  (fun p => (Function.uncurry R p,p.1)) '' (Q ×ˢ balls l M r)

include C in
theorem compact_graph : IsCompact (graph Q r R) :=
  (C.compact.prod (compact_balls l M r)).image_of_continuousOn
    (C.cont.prodMk continuousOn_fst)

def window := orbit C.compact_graph

theorem exact {V : Field M} (hV : V ∈ Q) (U : Field (fine l M)) :
    (U,V) ∈ C.window.region ↔ ∃ X ∈ balls l M r, R V X = U := by
  have a (g : Frames M) (z : Joint l M) (h : z ∈ graph Q r R) (e : rotate g z.2 = V) :
      action g z ∈ graph Q r R := by
    obtain ⟨⟨W,X⟩,⟨p,b⟩,rfl⟩ := h
    change rotate g W = V at e
    have k : rotate g W ∈ Q := e.symm ▸ hV
    exact ⟨(rotate g W,_),⟨k,turn_balls g b⟩,Prod.ext (C.overlap g W p k X b) rfl⟩
  rw [window,chart C.compact_graph a]
  constructor
  · rintro ⟨⟨W,X⟩,⟨_,b⟩,e⟩
    have d : W = V := congrArg Prod.snd e
    subst W
    exact ⟨X,b,congrArg Prod.fst e⟩
  · rintro ⟨X,b,e⟩
    exact ⟨(V,X),⟨hV,b⟩,Prod.ext e rfl⟩

def links (R : Sweep l M) (V : Field M) (X : Modes l M) : Moving l M :=
  fun j => R V X j.val

theorem recover {V : Field M} (hV : V ∈ Q) {X : Modes l M} (b : X ∈ balls l M r)
    (C : Chart Q r R) : restore l M (links R V X) = R V X := by
  have t := C.tree _ hV _ b
  have e : links R V X = takeFree l M (R V X) := by
    funext j
    rw [takeFree,fixes t]
    rfl
  rw [e,restored,fixes t]

theorem exact_fiber {V : Field M} (hV : V ∈ Q) :
    C.window.fiber V = links R V '' balls l M r := by
  ext z
  change (restore l M z,V) ∈ C.window.region ↔ _
  rw [C.exact hV]
  constructor
  · rintro ⟨X,b,e⟩
    exact ⟨X,b,funext fun j => by rw [links,e]; exact free_value _ _ j⟩
  · rintro ⟨X,b,rfl⟩
    exact ⟨X,b,(C.recover hV b).symm⟩

end Chart
end Window

end
end YMCS.Torus.Vacuum.Comparison
