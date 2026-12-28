import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Eval
import HodgeLean.Blocks.Weil.Derivation

/-!
# Shared Definitions for Split Unitary Period Domain & Counting (Paper B, Sections 2–4)

Matches `papers/cm-degrees/paper.tex` lines 55–155.
Pure Mathlib + `HodgeLean.Blocks.Weil.Derivation` (zero `sorry`).
-/

open scoped Matrix ComplexOrder TensorProduct

noncomputable section

namespace Specs.SplitUnitaryDomain

/-- Complex Gaussian rational predicate `z ∈ ℚ(i)`. -/
def isGaussianRat (z : ℂ) : Prop :=
  (∃ a : ℚ, z.re = a) ∧ (∃ b : ℚ, z.im = b)

/-- Complex Gaussian integer predicate `z ∈ ℤ[i]`. -/
def isGaussianInt (z : ℂ) : Prop :=
  (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b)

/-- Hermitian form `diag(I_n, -I_n)` on `ℂ^{2n}`. -/
def diagForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℂ)

/-- Skew-Hermitian initial complex structure `J_0 = diag(i I_n, -i I_n)`. -/
def J0 (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0
    0 ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))

/-- Change-of-basis matrix `P = [[I, iI], [I, -iI]]` transforming `diag(I, -I)` to `2 [[0, iI], [-iI, 0]]`. -/
def basisP (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    (1 : Matrix (Fin n) (Fin n) ℂ) ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))

/-- Transformed Hermitian form `[[0, iI], [-iI, 0]]`. -/
def antiForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) 0

/-- Polynomial unipotent-pair chart matrix `u(B, C) = [[I, B], [0, I]] * [[I, 0], [C, I]]`. -/
def chartU {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) B 0 1 *
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 C 1

/-- Conjugated chart matrix in the original `diag(I_n, -I_n)` basis. -/
def chartUOrig {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  basisP n * chartU B C * (basisP n)⁻¹

/-- Hermitian upper-half-space coordinate `Z(B, C) = B + i (I + i C)⁻¹`. -/
def chartZ {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  B + Complex.I • ((1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • C)⁻¹

/-- Imaginary part `(Z - Zᴴ) / (2i)` of a complex matrix. -/
def matIm {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 * Complex.I)⁻¹ • (Z - Zᴴ)

/-- Split unitary period domain `DD_n = {Z ∈ M_n(ℂ) | (Z - Zᴴ)/(2i) > 0}`. -/
def SplitDomain (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {Z | (matIm Z).PosDef}

/-- A matrix preserves `diag(I_n, -I_n)`. -/
def InUnitary (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  Mᴴ * diagForm n * M = diagForm n

/-- Special unitary group `SU(n, n)(ℂ)` inside `M_{2n}(ℂ)`. -/
def InSU (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  InUnitary n M ∧ M.det = 1

/-- `ℚ(i)`-rational unitary matrices preserving `diag(I_n, -I_n)`. -/
def InSUQ (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  InSU n M ∧ ∀ i j, isGaussianRat (M i j)

/-- Rational Lie algebra `𝔰 = 𝔰𝔲(n, n)(ℚ)`: `ℚ(i)`-matrices with `Xᴴ H + H X = 0` and `tr X = 0`. -/
def suLieQ (n : ℕ) : Submodule ℚ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) where
  carrier := {X | (∀ i j, isGaussianRat (X i j)) ∧
    Xᴴ * diagForm n + diagForm n * X = 0 ∧ X.trace = 0}
  add_mem' := by
    intro X Y ⟨hXr, hXu, hXt⟩ ⟨hYr, hYu, hYt⟩
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rcases hXr i j with ⟨⟨ax, hax⟩, ⟨bx, hbx⟩⟩
      rcases hYr i j with ⟨⟨ay, hay⟩, ⟨by_, hby⟩⟩
      exact ⟨⟨ax + ay, by simp [hax, hay]⟩, ⟨bx + by_, by simp [hbx, hby]⟩⟩
    · rw [Matrix.conjTranspose_add, add_mul, mul_add]
      calc Xᴴ * diagForm n + Yᴴ * diagForm n + (diagForm n * X + diagForm n * Y)
          = (Xᴴ * diagForm n + diagForm n * X) + (Yᴴ * diagForm n + diagForm n * Y) := by abel
        _ = 0 := by rw [hXu, hYu, add_zero]
    · rw [Matrix.trace_add, hXt, hYt, add_zero]
  zero_mem' := ⟨fun _ _ => ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, by simp, by simp⟩
  smul_mem' := by
    intro q X ⟨hXr, hXu, hXt⟩
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rcases hXr i j with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨⟨q * a, by simp [Algebra.smul_def, ha]⟩, ⟨q * b, by simp [Algebra.smul_def, hb]⟩⟩
    · have hq : ∀ (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ), q • Y = (q : ℂ) • Y := by
        intro Y; ext i j
        change q * Y i j = (q : ℂ) * Y i j
        exact Rat.smul_def q (Y i j)
      have hc : (q • X)ᴴ = (q : ℂ) • Xᴴ := by
        rw [hq X]; ext i j; simp [Matrix.conjTranspose_apply]
      rw [hc, hq X, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hXu, smul_zero]
    · simp [Matrix.trace_smul, hXt]

/-- Real Lie algebra `𝔰_ℝ = 𝔰𝔲(n, n)(ℝ)`. -/
def suLieR (n : ℕ) : Submodule ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) where
  carrier := {X | Xᴴ * diagForm n + diagForm n * X = 0 ∧ X.trace = 0}
  add_mem' := by
    intro X Y ⟨hXu, hXt⟩ ⟨hYu, hYt⟩
    refine ⟨?_, by rw [Matrix.trace_add, hXt, hYt, add_zero]⟩
    rw [Matrix.conjTranspose_add, add_mul, mul_add]
    calc Xᴴ * diagForm n + Yᴴ * diagForm n + (diagForm n * X + diagForm n * Y)
        = (Xᴴ * diagForm n + diagForm n * X) + (Yᴴ * diagForm n + diagForm n * Y) := by abel
      _ = 0 := by rw [hXu, hYu, add_zero]
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    intro r X ⟨hXu, hXt⟩
    refine ⟨?_, by simp [Matrix.trace_smul, hXt]⟩
    have hc : (r • X)ᴴ = r • Xᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hXu, smul_zero]

/-- Complex structure `J(g) = g J_0 g⁻¹` on `ℂ^{2n}`. -/
def complexStruct {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  g * J0 n * g⁻¹

/-- Real coordinate parameterization of `n × n` Hermitian matrices (dimension `n²`). -/
def hermitianCoordCount (n : ℕ) : ℕ := n * n

/-- Canonical embedding of `ℝ^{n²}` into `n × n` Hermitian matrices:
diagonal entries on `i = j`, real/imaginary parts on `i < j`. -/
def hermOfVec (n : ℕ) (x : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if i = j then (x i i : ℂ)
    else if i < j then (x i j : ℂ) + Complex.I * (x j i : ℂ)
    else (x j i : ℂ) - Complex.I * (x i j : ℂ)

/-- Real dimension `b = 2n²` of the box parameter space `(B, C)`. -/
def boxDim (n : ℕ) : ℕ := 2 * (n * n)

/-- Grid points of denominator `T` in a box `[lo, hi] ⊂ (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)`. -/
def boxGrid {n : ℕ} (lo hi : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) (T : ℕ) :
    Set ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
  {p | (∀ i j, lo.1 i j ≤ p.1 i j ∧ p.1 i j ≤ hi.1 i j ∧
          ∃ a : ℤ, p.1 i j = (a : ℝ) / (T : ℝ)) ∧
       (∀ i j, lo.2 i j ≤ p.2 i j ∧ p.2 i j ≤ hi.2 i j ∧
          ∃ a : ℤ, p.2 i j = (a : ℝ) / (T : ℝ))}

/-- Principal congruence subgroup `Γ(N) ⊂ SU(n, n)(ℤ[i])` of level `N`. -/
def principalCongruence (n N : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  {M | InSU n M ∧ (∀ i j, isGaussianInt (M i j)) ∧
       ∀ i j, ∃ Q : ℂ, isGaussianInt Q ∧ M i j - (1 : Matrix _ _ ℂ) i j = (N : ℂ) * Q}

/-- Induced complex structure acting on the real vector space `W_1 = (ℂ^{2n})^r` viewed as
`ℚ^{2gr}` (real and imaginary parts of each `ℂ`-coordinate). -/
abbrev RealH1 (n : ℕ) := Fin (2 * n) → ℂ

/-- Action of a complex linear operator `X` on the `j`-th exterior power `⋀^j_ℝ (V^r)`. -/
def extPowerDeriv {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    (X : M →ₗ[R] M) (j : ℕ) : ⋀[R]^j M →ₗ[R] ⋀[R]^j M :=
  HodgeBlocks.derivationExt X j

/-- The `ℚ`-vector space `W_1 = ℚ^{4n}` (representing `H¹(A_0, ℚ) = ℚ(i)^{2n}`). -/
abbrev W1 (n : ℕ) := Fin (2 * n) → (ℚ × ℚ)

/-- Multiplication by `i` on `W1 n`: `(a, b) ↦ (-b, a)`. -/
def iAct (n : ℕ) : W1 n →ₗ[ℚ] W1 n where
  toFun v k := (-(v k).2, (v k).1)
  map_add' u v := by funext k; ext <;> simp <;> ring
  map_smul' c v := by funext k; ext <;> simp

/-- Canonical index equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def idxEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Gaussian rational multiplication on `ℚ × ℚ`. -/
def gmul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact action of a `ℚ(i)`-matrix `X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ℚ × ℚ)`
on `W1 n = (Fin (2 * n) → ℚ × ℚ)` using Gaussian-rational multiplication `(a,b)*(c,d) = (ac-bd, ad+bc)`. -/
def matActW1 {n : ℕ} (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ℚ × ℚ)) :
    W1 n →ₗ[ℚ] W1 n where
  toFun v k :=
    ∑ l : Fin n ⊕ Fin n, gmul (X ((idxEquiv n).symm k) l) (v (idxEquiv n l))
  map_add' u v := by
    funext k
    apply Prod.ext <;>
    · simp only [Pi.add_apply, Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add, gmul,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
  map_smul' c v := by
    funext k
    apply Prod.ext <;>
    · simp only [Pi.smul_apply, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, RingHom.id_apply, gmul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- Embed a `ℚ(i)`-matrix into `M_{2n}(ℂ)`. -/
def toComplexMat {n : ℕ} (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ℚ × ℚ)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fun i j => ((X i j).1 : ℂ) + Complex.I * ((X i j).2 : ℂ)

/-- Predicate that a `ℚ(i)`-matrix lies in `𝔰 = 𝔰𝔲(n, n)(ℚ)`. -/
def inSuLieQ {n : ℕ} (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ℚ × ℚ)) : Prop :=
  toComplexMat X ∈ suLieQ n

/-- Predicate that a `ℚ(i)`-matrix has `ℤ[i]` entries. -/
def isIntMat {ι κ : Type*} (X : Matrix ι κ (ℚ × ℚ)) : Prop :=
  ∀ i j, (∃ a : ℤ, (X i j).1 = a) ∧ (∃ b : ℤ, (X i j).2 = b)

/-- Real `2n × 2n` matrix acting on `Fin r → W1 n` via a `ℚ(i)`-matrix `M : r × s` of endomorphisms. -/
def blockMatAct {n r s : ℕ}
    (M : Matrix (Fin r) (Fin s) (ℚ × ℚ)) :
    (Fin s → W1 n) →ₗ[ℚ] (Fin r → W1 n) where
  toFun v i k :=
    ∑ j : Fin s, gmul (M i j) (v j k)
  map_add' u v := by
    funext i k
    apply Prod.ext <;>
    · simp only [Pi.add_apply, Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add, gmul,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  map_smul' c v := by
    funext i k
    apply Prod.ext <;>
    · simp only [Pi.smul_apply, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, RingHom.id_apply, gmul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Row selector for contraction: row `0` is `α`, row `r > 0` is `φ (r - 1)`. -/
def contractRowFn {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (φ : Fin (j - 1) → Module.Dual ℚ V)
    (α : Module.Dual ℚ V) (r : Fin j) : Module.Dual ℚ V :=
  if h : r.val = 0 then α else φ ⟨r.val - 1, by omega⟩

/-- Determinant underlying `contractDual`. -/
def contractDualDet {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (φ : Fin (j - 1) → Module.Dual ℚ V)
    (u : Fin j → V) (α : Module.Dual ℚ V) : ℚ :=
  (Matrix.of (fun r c : Fin j => contractRowFn hj φ α r (u c))).det

/-- Helper mapping a `j`-tuple of vectors to its contraction functional in `V**`. -/
def contractDualFun {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (φ : Fin (j - 1) → Module.Dual ℚ V) (u : Fin j → V) :
    Module.Dual ℚ (Module.Dual ℚ V) where
  toFun := contractDualDet hj φ u
  map_add' α β := by
    let M : Matrix (Fin j) (Fin j) ℚ :=
      Matrix.of (fun r c : Fin j => contractRowFn hj φ α r (u c))
    let r0 : Fin j := ⟨0, by omega⟩
    have h1 : Matrix.of (fun r c : Fin j => contractRowFn hj φ (α + β) r (u c)) =
        M.updateRow r0 ((fun c => α (u c)) + (fun c => β (u c))) := by
      ext r c; by_cases hr : r = r0
      · subst hr; simp [M, r0, contractRowFn]
      · have hne : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        simp [M, r0, contractRowFn, hr, hne]
    have h2 : Matrix.of (fun r c : Fin j => contractRowFn hj φ β r (u c)) =
        M.updateRow r0 (fun c => β (u c)) := by
      ext r c; by_cases hr : r = r0
      · subst hr; simp [M, r0, contractRowFn]
      · have hne : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        simp [M, r0, contractRowFn, hr, hne]
    have h3 : M.updateRow r0 (fun c => α (u c)) = M := by
      ext r c; by_cases hr : r = r0
      · subst hr; simp [M, r0, contractRowFn]
      · simp [M, r0, hr]
    unfold contractDualDet
    rw [h1, h2, Matrix.det_updateRow_add, h3]
  map_smul' q α := by
    let M : Matrix (Fin j) (Fin j) ℚ :=
      Matrix.of (fun r c : Fin j => contractRowFn hj φ α r (u c))
    let r0 : Fin j := ⟨0, by omega⟩
    have h1 : Matrix.of (fun r c : Fin j => contractRowFn hj φ (q • α) r (u c)) =
        M.updateRow r0 (q • (fun c => α (u c))) := by
      ext r c; by_cases hr : r = r0
      · subst hr; simp [M, r0, contractRowFn]
      · have hne : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        simp [M, r0, contractRowFn, hr, hne]
    have h3 : M.updateRow r0 (fun c => α (u c)) = M := by
      ext r c; by_cases hr : r = r0
      · subst hr; simp [M, r0, contractRowFn]
      · simp [M, r0, hr]
    change (Matrix.of fun r c : Fin j => contractRowFn hj φ (q • α) r (u c)).det = q * M.det
    rw [h1, Matrix.det_updateRow_smul, h3]

private lemma contractDualDet_update_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (φ : Fin (j - 1) → Module.Dual ℚ V)
    (α : Module.Dual ℚ V) (u : Fin j → V) (c : Fin j) (z : V) :
    Matrix.of (fun r k : Fin j => contractRowFn hj φ α r (Function.update u c z k)) =
      (Matrix.of fun r k : Fin j => contractRowFn hj φ α r (u k)).updateCol c
        (fun r => contractRowFn hj φ α r z) := by
  ext r k
  by_cases hk : k = c
  · subst hk; simp [Function.update, Matrix.updateCol]
  · simp [Function.update, Matrix.updateCol, hk]

/-- Alternating map underlying `contractDual`. -/
def contractDualAlt {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (φ : Fin (j - 1) → Module.Dual ℚ V) :
    V [⋀^Fin j]→ₗ[ℚ] Module.Dual ℚ (Module.Dual ℚ V) where
  toFun := contractDualFun hj φ
  map_update_add' := by
    intro inst u c x y
    obtain rfl : inst = instDecidableEqFin j := Subsingleton.elim _ _
    apply LinearMap.ext; intro α
    show (Matrix.of fun r k : Fin j =>
        contractRowFn hj φ α r (Function.update u c (x + y) k)).det =
      (Matrix.of fun r k : Fin j =>
        contractRowFn hj φ α r (Function.update u c x k)).det +
      (Matrix.of fun r k : Fin j =>
        contractRowFn hj φ α r (Function.update u c y k)).det
    rw [contractDualDet_update_eq, contractDualDet_update_eq, contractDualDet_update_eq]
    have hadd : (fun r => contractRowFn hj φ α r (x + y)) =
        (fun r => contractRowFn hj φ α r x) + (fun r => contractRowFn hj φ α r y) :=
      funext fun r => map_add (contractRowFn hj φ α r) x y
    rw [hadd]
    exact Matrix.det_updateCol_add _ c _ _
  map_update_smul' := by
    intro inst u c q x
    obtain rfl : inst = instDecidableEqFin j := Subsingleton.elim _ _
    apply LinearMap.ext; intro α
    show (Matrix.of fun r k : Fin j =>
        contractRowFn hj φ α r (Function.update u c (q • x) k)).det =
      q * (Matrix.of fun r k : Fin j =>
        contractRowFn hj φ α r (Function.update u c x k)).det
    rw [contractDualDet_update_eq, contractDualDet_update_eq]
    have hsmul : (fun r => contractRowFn hj φ α r (q • x)) =
        q • (fun r => contractRowFn hj φ α r x) :=
      funext fun r => map_smul (contractRowFn hj φ α r) q x
    rw [hsmul]
    exact Matrix.det_updateCol_smul _ c _ _
  map_eq_zero_of_eq' := by
    intro u c₁ c₂ hu hc
    apply LinearMap.ext; intro α
    show contractDualDet hj φ u α = 0
    exact Matrix.det_zero_of_column_eq hc fun r => by
      change contractRowFn hj φ α r (u c₁) = contractRowFn hj φ α r (u c₂)
      rw [hu]

/-- Explicit contraction of `v ∈ ⋀^j_ℚ V` with `φ : Fin (j - 1) → Dual ℚ V`, yielding a vector in `V**`. -/
def contractDual {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (φ : Fin (j - 1) → Module.Dual ℚ V) (v : ⋀[ℚ]^j V) :
    Module.Dual ℚ (Module.Dual ℚ V) :=
  exteriorPower.alternatingMapLinearEquiv (contractDualAlt hj φ) v

/-- Proper contraction support subspace for finite-dimensional `V`:
vectors `w ∈ V` whose evaluation `Dual.eval ℚ V w` equals `contractDual hj φ v` for some `φ`. -/
def supportSub {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℕ} (hj : 1 ≤ j) (v : ⋀[ℚ]^j V) : Submodule ℚ V :=
  Submodule.span ℚ {w : V | ∃ φ : Fin (j - 1) → Module.Dual ℚ V,
    Module.Dual.eval ℚ V w = contractDual hj φ v}

/-- `ℓ_∞` norm of an integer coordinate vector with respect to a basis `b`. -/
def supNormCoord {ι : Type*} [Fintype ι] (c : ι → ℤ) : ℕ :=
  Finset.univ.sup fun i => (c i).natAbs

/-- Rational Weil projector `π_W` on `⋀^{2n}_ℂ (ℂ ⊗_ℚ W1 n)` selecting the two pure
`K`-eigenspace top exterior powers `(2n, 0)` and `(0, 2n)` (via `(2+i)`-interpolation). -/
def weilTwoPlusI (n : ℕ) : W1 n →ₗ[ℚ] W1 n :=
  (2 : ℚ) • LinearMap.id + iAct n

/-- Mixed eigenvalue of `2 + i` on the `(p, 2n - p)` K-eigenspace summand: `(2 + i)^p (2 - i)^{2n - p}`. -/
def weilMixedEigenvalue (n p : ℕ) : ℂ :=
  (2 + Complex.I) ^ p * (2 - Complex.I) ^ (2 * n - p)

/-- Standard diagonal `D^n ⊂ D^n × D^n` basis subspace (pairs `(x, x)` in `W1 n`). -/
def diagSubspace (n : ℕ) : Submodule ℚ (W1 n) where
  carrier := {v | ∀ j : Fin n,
    v (idxEquiv n (.inl j)) = v (idxEquiv n (.inr j))}
  add_mem' ha hb j := by simp [ha j, hb j]
  zero_mem' _ := rfl
  smul_mem' c v hv j := by simp [hv j]

end Specs.SplitUnitaryDomain
