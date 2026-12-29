import SeamScale
/-!
# Only four adjacent-date pairs can meet both sides of a cut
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
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}

abbrev Date (cut : SiteCut.Cut N) := ZMod (N cut.axis).val

def edges (cut : SiteCut.Cut N) : Finset (Date cut) :=
  {0,↑(cut.width-1:ℕ),↑cut.width,↑((N cut.axis).val-1:ℕ)}

lemma edge_count (cut : SiteCut.Cut N) : (edges cut).card ≤ 4 := by
  unfold edges
  exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))))

lemma either_date {t : Date cut} (h : t ∉ edges cut) :
    (0 < t.val ∧ t.val < cut.width ∧ 0 < (t+1).val ∧ (t+1).val < cut.width) ∨
      (cut.width < t.val ∧ cut.width < (t+1).val) := by
  have f := ZMod.val_lt t
  have g := cut.period_width
  have u := cut.two
  have a : t.val ≠ 0 ∧ t.val ≠ cut.width-1 ∧ t.val ≠ cut.width ∧
      t.val ≠ (N cut.axis).val-1 := by
    simp only [edges,mem_insert,mem_singleton,not_or] at h
    have y (m : ℕ) (d : t.val = m) : t = m := d ▸ (ZMod.natCast_zmod_val _).symm
    exact ⟨fun p => h.1 ((ZMod.val_eq_zero _).mp p),fun p => h.2.1 (y _ p),
      fun p => h.2.2.1 (y _ p),fun p => h.2.2.2 (y _ p)⟩
  have w : (t+1).val = t.val + 1 := by
    rw [← ZMod.natCast_zmod_val t,← Nat.cast_one (R:=Date cut),← Nat.cast_add,
      ZMod.val_natCast_of_lt (by omega),ZMod.natCast_zmod_val]
  omega

def placeAt (cut : SiteCut.Cut N) (t : Date cut) (x : Site N) :=
  Function.update x cut.axis (t + cut.base)

lemma locate (cut : SiteCut.Cut N) (t : Date cut) (x : Site N) :
    cut.height (placeAt cut t x) = t.val := by
  simp [SiteCut.Cut.height,SiteCut.Cut.coord,placeAt]

#print axioms edge_count
#print axioms either_date
#print axioms locate

end Seam

end YMCS.Marked.FiniteLevel.Flow
