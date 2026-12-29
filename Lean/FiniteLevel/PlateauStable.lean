import PlateauDepth
/-!
# The finite-rank threshold under an arbitrary common volume subtraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open ThinDisk ThinDisk.Pack

lemma score_adjust (F : Box) (z x y : ℝ) (r : ℕ) :
    OneSquare.score (fun t => Slab.shifted F z t x y) (r+1) 1 =
      OneSquare.score (fun t => F t x y) (r+1) 1 := by
  rw [show (fun t => Slab.shifted F z t x y) = fun t => F t x y - t*(-(x*y*z)) by
    funext t; unfold Slab.shifted; ring]
  exact score_shift _ _ _ _

theorem last (o : 0 < r) (e : 0 ≤ δ) (q : δ ≤ 1/128)
    (h : Patch F r ((2:ℝ)^widths r * 3) δ (2^doublings r))
    (a : Trace (Slab.shifted F z)) : Stable (Slab.shifted F z) r := by
  obtain ⟨S⟩ := spectra a
  refine stabilization S o ?_
  intro x i y j
  have p := one_pos.trans_le i.1
  have u := one_pos.trans_le j.1
  have l := widths_enough r
  have c : 3 ≤ (2:ℝ)^widths r * 3 := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=widths r)]
  have b := h x ⟨i.1,i.2.trans l⟩ y ⟨j.1,j.2.trans l⟩
  have v := (b.score o c e q).trans (budget r q e)
  rw [← score_adjust F z x y] at v
  have g := S.heat _ _ (mul_pos p one_pos) (mul_pos u one_pos)
  simp only [Spectrum.value,mul_one] at g ⊢
  have t : reserve r 0 < 1 := by simpa using reserve_small r 0 (Nat.zero_le 4)
  exact (restore g one_pos (Nat.succ_pos r) (v.trans_lt t)).2.trans v

def rounds (r : ℕ) := widths r + doublings r

def margin (r : ℕ) := (1/128) / (16 * factor^rounds r)

lemma margin_pos (r : ℕ) : 0 < margin r := by
  have p := factor_pos
  unfold margin
  positivity

theorem stabilize (o : 0 < r) (w : Trace F) (a : Trace (Slab.shifted (zoom F (doublings r)) z))
    (h : ∀ x ∈ Set.Icc (1:ℝ) 3, ∀ y ∈ Set.Icc (1:ℝ) 3,
      Flat (fun t => F t x y) r 3 (margin r)) :
    Stable (Slab.shifted (zoom F (doublings r)) z) r := by
  have p := factor_pos
  have e := margin_pos r
  have g : Patch F r 3 (16*margin r) 1 := by
    intro x i y j
    exact (h x i y j).begin (w.lists (one_pos.trans_le i.1)
      (one_pos.trans_le j.1)).choose_spec le_rfl e.le
  have c : factor^(widths r+doublings r)*(16*margin r) = 1/128 := by
    unfold margin rounds
    field_simp
  have b := g.finish (m:=widths r) (n:=doublings r) w le_rfl
    (by positivity) (by linarith only [c])
  exact last o (by positivity) c.le b a

#print axioms score_adjust
#print axioms last
#print axioms margin_pos
#print axioms stabilize
end YMCS.Marked.FiniteLevel.Plateau
