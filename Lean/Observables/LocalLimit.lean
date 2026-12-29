import LocalGauge

/-!
# A finite-torus conclusion from two local statements
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}
open YMCS.Marked.XJ.Match.Compatible
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {N : Shape} {q H G : ℝ}
variable {J K : Type} [Fintype J] [Fintype K]
open YMCS.Marked.XJ.Match.Compatible.LocalLift renaming diagonal → diagMass


def UniformInterpolation (τ : ℝ) :=
  ∃ Z L : ℝ, 0 ≤ Z ∧ ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ : ℝ, 0 < μ ∧ Interpolation l τ Z μ

def chartAt (l : ℕ+) (τ Z μ r t : ℝ) :=
  ∀ {k : ℤ} (p : Setup l τ k), p.s₂.r = r → p.t = t → Realization p Z μ

def UniformCharts (τ : ℝ) :=
  ∀ (l : ℕ+) (Z μ : ℝ), Odd l.val → 32 ≤ l.val → 0 ≤ Z → 0 < μ → chartFee Z ≤ l.val →
    Centre.AnalyticCentres l τ → NearZero (chartAt l τ Z μ)

lemma local_required {Z : ℝ} (z : 0 ≤ Z)
    (g : (2*reserve (chartFee Z)^5)^2 ≤ (l.val:ℝ)) (hl : 32 ≤ l.val)
    (c : Interpolation l τ Z μ) (p : Setup l τ k)
    (t : smallRate μ p.s₂.r p.t ∧ chartAt l τ Z μ p.s₂.r p.t) :
    Required p := by
  obtain ⟨v,u⟩ := le_min_iff.mp t.1
  exact real_required (by unfold chartFee;positivity) u g hl (both_inputs c (t.2 p rfl rfl) v)

theorem fixed_torus (ht : 0 < τ) (s : UniformInterpolation τ) (x : UniformCharts τ)
    (k : ℤ) {g R : ℝ} (hg : 0 < g) (hr : 0 < R) : FixedTorusLimit g k R := by
  obtain ⟨Z,L,z,h⟩ := s
  obtain ⟨A,u⟩ := Centre.uniform_centres ht
  obtain ⟨D,w⟩ := two_construction ht
  obtain ⟨l,m,o,p,a,b,t,v,y⟩ := factors
    (max (max L A) (max (max D (chartFee Z)) ((2*reserve (chartFee Z)^5)^2)))
  obtain ⟨t₁,t₂⟩ := max_lt_iff.mp t
  obtain ⟨v₁,v₂⟩ := max_lt_iff.mp v
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp t₁
  obtain ⟨m₁,m₂⟩ := max_lt_iff.mp v₁
  obtain ⟨f₁,l₄⟩ := max_lt_iff.mp t₂
  obtain ⟨l₃,b₁⟩ := max_lt_iff.mp f₁
  obtain ⟨f₂,m₄⟩ := max_lt_iff.mp v₂
  obtain ⟨m₃,b₂⟩ := max_lt_iff.mp f₂
  obtain ⟨μ,i,c⟩ := h l o a l₁
  obtain ⟨ν,j,d⟩ := h m p b m₁
  have left := x l Z μ o a z i b₁.le (u l o (by omega) l₂)
  have right := x m Z ν p b z j b₂.le (u m p (by omega) m₂)
  obtain ⟨p₁,p₂,e,f,r⟩ := w l m o p a b l₃ m₃ y k _ _
    (NearZero.both (choose_rate i) left) (NearZero.both (choose_rate j) right)
  exact r (local_required z l₄.le a c p₁ e) (local_required z m₄.le b d p₂ f) hg hr

#print axioms local_required
#print axioms fixed_torus

end YMCS.Descent.First
