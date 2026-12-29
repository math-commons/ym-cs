import CloverShellCutTail
/-! Mesh-independent control of the unscaled signed diagonal difference. Truncation errors decay geometrically on both meshes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

def twoBands (k : ℤ) (A D : ℝ) (r : Mesh 1) :=
  BandCap (beta 1 r.a) k r.sides A ∧ BandCap (beta 1 r.a) k (cube r.ref) D

theorem both_bands (k : ℤ) (h : L ∈ sizes) : ∃ A D, ∀ᶠ r in approach thermalNode L,
    twoBands k A D r := by
  obtain ⟨A,v⟩ := band_cap k h
  obtain ⟨D,t⟩ := band_cap k (L:=fun _ => 1) (fun _ => zero_lt_one)
  exact ⟨A,D,v.and ((ref_grid_limit L).eventually t)⟩

theorem diagonal_bound (k : ℤ) (h : L ∈ sizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in approach thermalNode L, |firstReal k r| * r.a^3 ≤ C := by
  obtain ⟨A,D,t⟩ := both_bands k h
  refine ⟨amplitude A + amplitude D,add_pos (amplitude_pos _) (amplitude_pos _),?_⟩
  filter_upwards [t] with r v
  have y := pow_pos r.pos 3
  have g := (beta_pos r).le
  rw [firstReal,abs_div,abs_of_pos y,div_mul_cancel₀ _ y.ne']
  exact (abs_sub _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (mean_bound g v.1 _ _))
    ((Complex.abs_re_le_norm _).trans (mean_bound g v.2 _ 0)))

def cutFirst (k : ℤ) (m : ℕ) (r : Mesh 1) :=
  ((cutMean (beta 1 r.a) k r.sides (diag 0) m).re -
    (cutMean (beta 1 r.a) k (cube r.ref) (diag 0) m).re) / r.a^3

lemma cut_first_error {A D : ℝ} {o : Mesh 1} (h : twoBands k A D o) (m : ℕ) :
    |firstReal k o - cutFirst k m o| * o.a^3 ≤ (amplitude A + amplitude D) * rate^m := by
  have t := (beta_pos o).le
  have y := pow_pos o.pos 3
  rw [firstReal,cutFirst,← sub_div,abs_div,abs_of_pos y,div_mul_cancel₀ _ y.ne',
    sub_sub_sub_comm,← Complex.sub_re,← Complex.sub_re,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (cut_error t h.1 _ _ m))
    ((Complex.abs_re_le_norm _).trans (cut_error t h.2 _ 0 m)))

end Unpaired

end YMCS.Marked.Shell
end
