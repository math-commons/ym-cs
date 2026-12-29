import SignalLimit
/-!
# An excitation test entirely in terms of signed admissible integrals
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut
variable {l n : ℕ} {d : ℝ} {c : Free.Span}

def Evidence (l : ℕ) (c : Free.Span) (n : ℕ) (d b : ℝ) :=
  ∃ (P : ℕ → Observation 1 2) (O : ℕ → Observation 1 slots) (ε : ℝ),
    tracks (pairPoints d n) P ∧ tracks (octetPoints d c) O ∧ 0 < ε ∧
    ∃ᶠ j in atTop, b * octetCost l d (O j) + ε ≤ pairValue l d (P j)

lemma evidence_iff {b : ℝ} (u : 0 < d) (w : d < c.size/2) (a : c.size/2 < (2*n:ℕ)/(3:ℝ)) :
    Evidence l c n d b ↔ b * Eight.source l c (probe01 d) < pairView l (probe01 d) (2*n) := by
  constructor
  · rintro ⟨P,O,ε,h,g,y,z⟩
    have v := le_of_tendsto_of_tendsto_of_frequently
      (((octet_limit l u w g).const_mul b).add_const ε) (pair_limit l u w a h) z
    linarith
  · intro t
    obtain ⟨P,p,q⟩ := MomentCap.exists_even one_pos (pair_ok u w a)
    obtain ⟨O,i,j⟩ := MomentCap.exists_even one_pos (octet_ok u w)
    let ε := (pairView l (probe01 d) (2*n) - b * Eight.source l c (probe01 d))/2
    refine ⟨P,O,ε,⟨p,q⟩,⟨i,j⟩,half_pos (sub_pos.mpr t),?_⟩
    have e : b * Eight.source l c (probe01 d) + ε < pairView l (probe01 d) (2*n) := by
      unfold ε; linarith
    obtain ⟨r,r₁,r₂⟩ := exists_between e
    have g := (((octet_limit l u w (O:=O) ⟨i,j⟩).const_mul b).add_const ε).eventually
      (gt_mem_nhds r₁)
    have h := (pair_limit l u w a (O:=P) ⟨p,q⟩).eventually (lt_mem_nhds r₂)
    exact (g.and h).frequently.mono fun _ m => (lt_trans m.1 m.2).le

def Signal (l : ℕ) (c : Free.Span) :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n : ℕ in atTop, ∃ d : ℝ, 0 < d ∧ d < c.size/2 ∧
    Evidence l c n d b

theorem signal_iff : Signal l c ↔ Ratio01 l c := by
  constructor
  · rintro ⟨b,p,h⟩
    refine ⟨b,p,(h.and_eventually (eventual_large c)).mono ?_⟩
    rintro i ⟨⟨z,u,w,v⟩,a⟩
    exact ⟨z,u,w,(evidence_iff u w a).mp v⟩
  · rintro ⟨b,p,h⟩
    refine ⟨b,p,(h.and_eventually (eventual_large c)).mono ?_⟩
    rintro i ⟨⟨z,u,w,v⟩,a⟩
    exact ⟨z,u,w,(evidence_iff u w a).mpr v⟩

end CapSignal

#print axioms CapSignal.evidence_iff
#print axioms CapSignal.signal_iff

end FiveBox
end YMCS.Marked.FiniteLevel
