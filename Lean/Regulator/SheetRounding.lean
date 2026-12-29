import SheetBound
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

def atStop (t x y F : ℝ) := meshOf (cell t x y) F⁻¹

lemma stop_side (p : 0 < R) (h : R⁻¹ ≤ F)
    (v : t ∈ shortSet R) :
    R*F ≤ ((roundSize t F⁻¹).val:ℝ) ∧ ((roundSize t F⁻¹).val:ℝ) ≤ (3*R)*F := by
  obtain ⟨b,d⟩ := short_size p v
  have f := (inv_pos.mpr p).trans_le h
  have z : F⁻¹ ≤ R := (inv_le_comm₀ f p).mpr h
  obtain ⟨i,j⟩ := rounded (p.trans b) (inv_pos.mpr f)
  rw [← le_inv_mul_iff₀' f,← inv_mul_le_iff₀' f]
  constructor <;> linarith

def ShortTriple (R t x y : ℝ) :=
  t ∈ shortSet R ∧ x ∈ shortSet R ∧ y ∈ shortSet R

lemma ShortTriple.live (h : ShortTriple R t x y) (p : 0 < R) :
    0 < t ∧ 0 < x ∧ 0 < y :=
  ⟨(short_ok p).1 _ h.1,(short_ok p).1 _ h.2.1,(short_ok p).1 _ h.2.2⟩

lemma ShortTriple.stop (h : ShortTriple R t x y) (p : 0 < R) (v : R⁻¹ ≤ F) :
    ∀ i, R*F ≤ ((atStop t x y F i).val:ℝ) ∧
      ((atStop t x y F i).val:ℝ) ≤ (3*R)*F := by
  intro i
  fin_cases i
  · exact stop_side p v h.2.1
  · exact stop_side p v h.2.2
  · exact stop_side p v h.1

end
end YMCS.Torus.ObservationGrid
