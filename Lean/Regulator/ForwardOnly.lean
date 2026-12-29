import FaceUnion
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ : ℝ}

variable {a : Cut l M} {f : Test (fine l M)} {g : Test M}
variable {I J : Laws (fine l M)} {A S T R : ℝ}

/-- The larger output domain accepts on small input faces and small noise,
without any assumption on the output. -/
def Forward (a : Cut l M) (r ρ : ℝ) :=
  ∀ U V, flat r U → (∀ e, defect ((V * (predict l M U)⁻¹) e) ≤ ρ) → a.accept U V = 1

theorem Forward.back (h : Forward a r ρ) (p : 0 ≤ s) (U : Field (fine l M)) :
    (a.fail p).w U ≤ (exterior (fine l M) r).w U + noiseCost M s ρ := by
  let z := (Test.sure M).rest
  have u : Covers a (exterior (fine l M) r) z ρ := by
    intro U V v
    by_cases b : flat r U
    · exact Or.inl (h U V b v)
    · right
      rw [exterior_one U b]
      exact le_add_of_nonneg_right (z.lo _)
  have n : (Test.back (Cut.whole l M) p z).w U = 0 := by
    simp [Test.back,Test.joint,z,Test.rest,Test.sure]
  simpa only [n,add_zero] using u.back p U

theorem Forward.rare (h : Forward a r ρ) (p : 0 ≤ s) (hr : 0 ≤ r)
    (v : Run W I J) (g : W.good) (w : W.positive) (b : Faces W I r A)
    (d : 3*count (fine l M)*exp (-A) + noiseCost M s ρ ≤ exp (-R)) :
    (a.fail p).rare W I R := by
  have x := free_good v g
  let z := (Test.sure (fine l M)).rest
  have m (U) : (a.fail p).w U ≤ (exterior (fine l M) r).w U + z.w U + noiseCost M s ρ :=
    (h.back p U).trans (add_le_add_left (le_add_of_nonneg_right (z.lo _)) _)
  have e {F : Field (fine l M) → ℝ} : (∫ U, F U*z.w U ∂prior (fine l M)) = 0 := by
    simp [z,Test.rest,Test.sure]
  have u := three_tests m I.ie (fun U => (x U).left) v.totals.2.1 w.1
  have j := three_tests m I.ip (fun U => (x U).right) v.totals.2.2 w.2
  rw [e,zero_div,add_zero] at u j
  exact ⟨u.trans ((add_le_add_left (face_union hr (fun U => (x U).left) I.ie w.1
        (fun e => (b e).1)) _).trans d),
    j.trans ((add_le_add_left (face_union hr (fun U => (x U).right) I.ip w.2
        (fun e => (b e).2)) _).trans d)⟩

end
end YMCS.Torus.Vacuum.Forest
