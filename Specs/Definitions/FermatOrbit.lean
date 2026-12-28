import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Shared Definitions for Fermat Hypersurface Orbits of Degree `3ℓ` (Paper C, Sections 2–6)

Matches `papers/fermat-fields/paper.tex` lines 48–178.
Pure Mathlib definitions (zero `sorry`).
-/

noncomputable section

namespace Specs.FermatOrbit

/-- Standard setup predicate: `ℓ = 12k - 1` is prime with `k ≥ 1`. -/
def IsValidFermatPrime (k ℓ : ℕ) : Prop :=
  1 ≤ k ∧ ℓ.Prime ∧ ℓ = 12 * k - 1

/-- The character tuple `a_ℓ = {1 ≤ x < 3ℓ : x ≡ 1 (mod 3), χ_ℓ(x) ∈ {0, -1}}`. -/
def orbitTuple (ℓ : ℕ) [Fact ℓ.Prime] : Finset ℕ :=
  (Finset.Ico 1 (3 * ℓ)).filter fun x =>
    x % 3 = 1 ∧ (legendreSym ℓ (x : ℤ) = 0 ∨ legendreSym ℓ (x : ℤ) = -1)

/-- Least positive residue of `u * x` modulo `m`. -/
def mulModPos (m u x : ℕ) : ℕ :=
  (u * x) % m

/-- Action of a unit `u ∈ (ZMod m)ˣ` on the tuple `a_ℓ` (by coordinatewise multiplication mod `m`). -/
def actTuple (ℓ : ℕ) (u : (ZMod (3 * ℓ))ˣ) (x : ℕ) : ℕ :=
  ((u.val.val * x) % (3 * ℓ))

/-- Age sum `∑_{x ∈ a_ℓ} (u * x mod 3ℓ)` of the translated tuple `u a_ℓ`. -/
def tupleAge (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod (3 * ℓ))ˣ) : ℕ :=
  ∑ x ∈ orbitTuple ℓ, actTuple ℓ u x

/-- Multiset image `u a_ℓ` inside `Multiset ℕ`. -/
def translatedMultiset (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod (3 * ℓ))ˣ) : Multiset ℕ :=
  (orbitTuple ℓ).val.map (actTuple ℓ u)

/-- Stabilizer subgroup `T = {u ∈ (ZMod 3ℓ)ˣ : u ≡ 1 (mod 3) ∧ χ_ℓ(u) = 1}`. -/
def stabT (ℓ : ℕ) [Fact ℓ.Prime] : Subgroup (ZMod (3 * ℓ))ˣ where
  carrier := {u |
    ZMod.castHom (dvd_mul_right 3 ℓ) (ZMod 3) u.val = 1 ∧
    legendreSym ℓ (u.val.val : ℤ) = 1}
  one_mem' := by
    have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
    refine ⟨by simp, ?_⟩
    have h1 : (1 : (ZMod (3 * ℓ))ˣ).val.val = 1 := by
      rw [Units.val_one, ZMod.val_one'' (by omega)]
    rw [h1]
    exact legendreSym.at_one ℓ
  mul_mem' := by
    intro a b ⟨ha3, haL⟩ ⟨hb3, hbL⟩
    refine ⟨by simp [map_mul, ha3, hb3], ?_⟩
    have hmod : ((a * b).val.val : ZMod ℓ) = (a.val.val : ZMod ℓ) * (b.val.val : ZMod ℓ) := by
      have h := congrArg (ZMod.castHom (dvd_mul_left ℓ 3) (ZMod ℓ)) (Units.val_mul a b)
      simp only [map_mul, ZMod.castHom_apply, ZMod.cast_eq_val] at h ⊢
      exact h
    have heq : legendreSym ℓ ((a * b).val.val : ℤ) =
        legendreSym ℓ ((a.val.val : ℤ) * (b.val.val : ℤ)) := by
      unfold legendreSym
      congr 1
      simpa [Int.cast_mul, Int.cast_natCast] using hmod
    rw [heq, legendreSym.mul, haL, hbL, one_mul]
  inv_mem' := by
    intro a ⟨ha3, haL⟩
    have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
    have hmul : a⁻¹ * a = 1 := inv_mul_cancel a
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun u : (ZMod (3 * ℓ))ˣ => ZMod.castHom (dvd_mul_right 3 ℓ) (ZMod 3) u.val) hmul
      simp only [Units.val_mul, map_mul, ha3, mul_one, Units.val_one, map_one] at h
      exact h
    · have hmod : ((a⁻¹ * a).val.val : ZMod ℓ) = (a⁻¹.val.val : ZMod ℓ) * (a.val.val : ZMod ℓ) := by
        have h := congrArg (ZMod.castHom (dvd_mul_left ℓ 3) (ZMod ℓ)) (Units.val_mul a⁻¹ a)
        simp only [map_mul, ZMod.castHom_apply, ZMod.cast_eq_val] at h ⊢
        exact h
      have h1 : legendreSym ℓ ((a⁻¹ * a).val.val : ℤ) = 1 := by
        rw [hmul, Units.val_one, ZMod.val_one'' (by omega)]
        exact legendreSym.at_one ℓ
      have heq : legendreSym ℓ ((a⁻¹ * a).val.val : ℤ) =
          legendreSym ℓ ((a⁻¹.val.val : ℤ) * (a.val.val : ℤ)) := by
        unfold legendreSym
        congr 1
        simpa [Int.cast_mul, Int.cast_natCast] using hmod
      rw [heq, legendreSym.mul, haL, mul_one] at h1
      exact h1

/-- Normalized Gauss sum product `ε = p^{-3k} ∏_{x ∈ a_ℓ} g(χ^x)` (`paper.tex` line 88). -/
def fermatGaussScalar (k ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) : ℂ :=
  ((p : ℂ) ^ (-(3 * k : ℤ))) * ∏ x ∈ orbitTuple ℓ, gaussSum (χ ^ x) ψ

/-- The explicit set `R = {1, 4, 16, 25, 31}` for `ℓ = 11` (`paper.tex` line 153). -/
def R11 : Finset ℕ := {1, 4, 16, 25, 31}

/-- The explicit set `a_{11} = {7, 10, 13, 19, 22, 28}` (`paper.tex` abstract). -/
def A11Set : Finset ℕ := {7, 10, 13, 19, 22, 28}

/-- Real generator `x = √3 (2π)^{-3} ∏_{j ∈ a_{11}} Γ(j/33)` (`paper.tex` line 151, `k=1`). -/
def x11 : ℝ :=
  Real.sqrt 3 * (2 * Real.pi) ^ (-(3 : ℤ)) *
    ∏ j ∈ A11Set, Real.Gamma ((j : ℝ) / 33)

/-- `A = x / √3` (`paper.tex` line 153). -/
def A11 : ℝ := x11 / Real.sqrt 3

/-- `B` obtained from `A` by replacing `{7, 10, 13, 19, 28}` with `R = {1, 4, 16, 25, 31}`. -/
def B11 : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℤ)) *
    (Real.Gamma (22 / 33) * ∏ j ∈ R11, Real.Gamma ((j : ℝ) / 33))

/-- `D = ∏_{j ∈ R} 2 sin(π j / 33)` (`paper.tex` line 153). -/
def D11 : ℝ :=
  ∏ j ∈ R11, (2 * Real.sin (Real.pi * (j : ℝ) / 33))

/-- `U(Y) = ∏_{j ∈ R} (1 - Y^j)(1 - Y^{33 - j}) ∈ ℤ[Y]` (`paper.tex` line 161). -/
def U11 : Polynomial ℤ :=
  ∏ j ∈ R11, ((1 - Polynomial.X ^ j) * (1 - Polynomial.X ^ (33 - j)))

/-- Minimal polynomial `X^{12} + 1034 X^6 - 11` over `ℤ` (`paper.tex` line 171). -/
def minPoly11 : Polynomial ℤ :=
  Polynomial.X ^ 12 + Polynomial.C 1034 * Polynomial.X ^ 6 - Polynomial.C 11

/-- Generalized dihedral group `(∏_{i : Fin r} C_{12}) ⋊ C_2` of order `2 · 12^r`,
modeling `Gal(M/ℚ)` for a compositum of `r` disjoint `D_{24}`-extensions over `E`. -/
@[ext]
structure GenDihedral12 (r : ℕ) where
  rot : Fin r → ZMod 12
  refl : Bool

instance (r : ℕ) : Group (GenDihedral12 r) where
  mul x y := ⟨x.rot + (if x.refl then -y.rot else y.rot), xor x.refl y.refl⟩
  one := ⟨0, false⟩
  inv x := ⟨if x.refl then x.rot else -x.rot, x.refl⟩
  mul_assoc a b c := by
    cases a with | mk ar af =>
    cases b with | mk br bf =>
    cases c with | mk cr cf =>
    cases af <;> cases bf <;> cases cf <;>
      apply GenDihedral12.ext <;> simp [HMul.hMul, Mul.mul, add_assoc] <;> abel
  one_mul a := by
    cases a with | mk ar af =>
    cases af
    · apply GenDihedral12.ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one]
    · apply GenDihedral12.ext
      · change (0 : Fin r → ZMod 12) + ar = ar; simp
      · rfl
  mul_one a := by
    cases a with | mk ar af =>
    cases af
    · apply GenDihedral12.ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one]
    · apply GenDihedral12.ext
      · change ar + -(0 : Fin r → ZMod 12) = ar; simp
      · rfl
  inv_mul_cancel a := by
    cases a with | mk ar af =>
    cases af
    · apply GenDihedral12.ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one]
    · apply GenDihedral12.ext
      · change ar + -ar = 0; simp
      · rfl

end Specs.FermatOrbit
