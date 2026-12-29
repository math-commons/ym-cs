import BellExpand
/-!
# Compactness of the set of accessible couplings
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

lemma good_subset (N : Shape) (k : ℤ) (β D w : ℝ) :
    goodSet N k β D w ⊆ Set.Icc 1 2 := by
  rintro x ⟨c,v⟩
  exact v.index

theorem good_compact (u : Band N β) (k : ℤ) (D w : ℝ) :
    IsCompact (goodSet N k β D w) := by
  let J := Set.Icc (1:ℝ) 2
  let K := interiorBand w ×ˢ J
  let A := {z : ℝ × ℝ | Contact N k β D w z.1 z.2}
  have j : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have s : A ⊆ K := fun _ v => ⟨v.center,v.index⟩
  have m : A = ⋂ t : J, {z ∈ K | penalized N k β D w z.1 t ≤ penalized N k β D w z.1 z.2} := by
    ext z
    rw [Set.mem_iInter]
    constructor
    · exact fun v t => ⟨s v,isMaxOn_iff.mp v.high t t.property⟩
    intro v
    have l := (v ⟨1,by norm_num [J]⟩).1
    exact ⟨l.1,l.2,isMaxOn_iff.mpr (fun y hy => (v ⟨y,hy⟩).2)⟩
  have a : IsClosed A := by
    rw [m]
    refine isClosed_iInter fun t => j.isClosed.isClosed_le ?_ ?_
    · unfold penalized
      fun_prop
    intro z h
    have l : 0 < β := by linarith only [u.2.1]
    have b := Stencil.logarithmic N k (mul_pos l (one_pos.trans_le h.2.1)).le
    have r : ContinuousAt (fun y : ℝ × ℝ => value N k (β*y.2)) z :=
      b.continuousAt.comp (f:=fun y : ℝ × ℝ => β*y.2) (by fun_prop)
    exact (r.sub (by fun_prop : ContinuousAt
      (fun y : ℝ × ℝ => V N * tax k D w * (y.2-y.1)^2) z)).continuousWithinAt
  have l : goodSet N k β D w = Prod.snd '' A := by
    ext x
    constructor
    · rintro ⟨c,v⟩
      exact ⟨(c,x),v,rfl⟩
    rintro ⟨z,v,rfl⟩
    exact ⟨z.1,v⟩
  rw [l]
  exact (j.of_isClosed_subset a s).image continuous_snd

#print axioms good_subset
#print axioms good_compact
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
