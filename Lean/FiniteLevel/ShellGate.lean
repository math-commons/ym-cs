import ShellLimit
/-!
# Local shell data and one thin-torus test imply the conditional clover gap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

variable {α : Type} {U : Filter α} [U.NeBot] {D : α → ℝ} {w : ℂ}

def Trials (U : Filter α) (l : ℕ) (c : Free.Span) (D : α → ℝ) (w : ℂ) :=
  Shell.Controlled U D (fun x => (D x:ℂ)^6 * two l c (D x))
    (fun x => (D x:ℂ)^48 * sixteen l c (D x)) w

omit [U.NeBot] in
theorem Trials.limits (a : Trials U l c D w) (p : ∀ᶠ x in U, 0 < D x) :
    Tendsto (fun x => (D x:ℂ)^6 * two l c (D x)) U (𝓝 w) ∧
    Clusters U l c D :=
  ⟨Shell.Controlled.pair a p,Packets.clusters (Shell.Controlled.realized a)⟩

theorem Trials.signal (a : Trials U l c D w) (ne : w ≠ 0)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : LocalPair.signal l c 2 :=
  cluster_signal ne d p (a.limits p).1 (a.limits p).2

theorem Trials.gap (a : Trials U l c D w) (o : 0 < r)
    (h : ThinDisk.test l r ∨ ThinDisk.wallTest l r) (ne : w ≠ 0)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l r :=
  ThinDisk.gap o h (a.signal ne d p)

def transverse := (3:ℂ) / (16 * (Real.pi:ℂ)^2)

lemma transverse_ne : transverse ≠ 0 := by
  have a : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold transverse
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ a))

theorem Trials.level (a : Trials U l c D transverse) (o : 0 < l)
    (h : ThinDisk.test l (2*l) ∨ ThinDisk.wallTest l (2*l))
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l (2*l) :=
  ThinDisk.level o h (a.signal transverse_ne d p)

#print axioms Trials.limits
#print axioms Trials.signal
#print axioms Trials.gap
#print axioms transverse_ne
#print axioms Trials.level

end YMCS.Marked.FiniteLevel.MixedUV
