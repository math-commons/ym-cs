import SchurBarePair
import CurlTrial
/-!
# A two-label Gaussian error trace suffices for the signed single-cube test
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

open Filter
open scoped Topology
open YMCS.Curvature.Block
open YMCS.Curvature.Block.Frame

open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Compatible XJ.Match.Compatible.Separated Shell
variable {α : Type} {U : Filter α} {D : α → ℝ} {P Q : α → ℂ}
variable {l r : ℕ} {c : Free.Span}


def PairedTest (R δ F K ε : ℝ) (Y Z : ℂ) : Prop :=
  ∃ (t : StartMark 8) (v : Fin 8 → ℂ),
    Arrival R δ F K ε t v ∧ (∀ j, ‖t.read {j} - Y‖ ≤ ε) ∧ ‖t.read univ - Z‖ ≤ ε ∧
    ∃ (u₁ u₂ z : ℂ), Shift R δ F K ε u₁ ∧ Shift R δ F K ε u₂ ∧ v 0 = u₁*u₂ + z ∧
    ∃ (L : ℕ+) (m n : ℕ), L.val = 8*m*n ∧ 0 < m ∧ 2 ≤ n ∧
    ∃ (β τ b : ℝ) (s : Frame τ (cube L) β (Schur.wilson (cube L))),
      0 < τ ∧ Trace τ s (pairInput L β n) z b ∧ b ≤ ε

lemma PairedTest.trial {R δ F K ε : ℝ} {Y Z : ℂ} (d : ℝ)
    (h : PairedTest R δ F K ε Y Z) :
    ∃ (L : ℕ+) (m n : ℕ), L.val = 8*m*n ∧ 0 < m ∧ 2 ≤ n ∧
      Trial d 3 F 0 0 0 R δ K ε Y Z (reading L n) := by
  obtain ⟨t,v,a,e,g,u,w,z,p,q,hv,L,m,n,lm,mp,np,β,τ,b,s,ht,f,y⟩ := h
  refine ⟨L,m,n,lm,mp,np,t,v,a,e,g,1,fun _ => 0,fun _ => z,fun _ => z,u,w,
    ⟨rfl,by simp,by simp⟩,p,q,?_,?_⟩
  · simpa using hv
  simpa using (input_bound s ht f).trans y

def PairedTests (U : Filter α) (P Q : α → ℂ) :=
  ∃ R δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∃ᶠ F : ℝ in atTop, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in U, PairedTest R δ F K ε (P x) (Q x)

theorem PairedTests.integral (D : α → ℝ) (s : PairedTests U P Q) : IntegralTests U D P Q := by
  obtain ⟨R,δ,K,h,k,a⟩ := s
  exact ⟨3,0,0,0,R,δ,K,by norm_num,le_rfl,le_rfl,le_rfl,zero_lt_one,h,k,
    a.mono fun _ t ε b => (t ε b).mono fun x g => g.trial (D x)⟩

theorem PairedTests.gap [U.NeBot]
    (f : PairedTests U (fun x => (D x:ℂ)^6 * two l c (D x))
      (fun x => (D x:ℂ)^48 * sixteen l c (D x)))
    (o : 0 < r) (h : ThinDisk.test l r ∨ ThinDisk.wallTest l r)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l r :=
  IntegralTests.gap (c:=c) (f.integral D) o h d p

#print axioms PairedTest.trial
#print axioms PairedTests.integral
#print axioms PairedTests.gap

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
