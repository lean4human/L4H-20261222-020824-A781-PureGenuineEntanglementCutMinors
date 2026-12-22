import Mathlib

abbrev PartyBasis {n : ℕ} (d : Fin n → ℕ) := (i : Fin n) → Fin (d i)
abbrev LeftBasis {n : ℕ} (d : Fin n → ℕ) (s : Finset (Fin n)) :=
  (i : {i : Fin n // i ∈ s}) → Fin (d i.1)
abbrev RightBasis {n : ℕ} (d : Fin n → ℕ) (s : Finset (Fin n)) :=
  (i : {i : Fin n // i ∉ s}) → Fin (d i.1)

def mergedBasis {n : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)}
    (x : LeftBasis d s) (y : RightBasis d s) : PartyBasis d :=
  fun i => if h : i ∈ s then x ⟨i,h⟩ else y ⟨i,h⟩

def factorsAcross {n : ℕ} {d : Fin n → ℕ} (ψ : PartyBasis d → ℂ) (s : Finset (Fin n)) : Prop :=
  ∃ (a : LeftBasis d s → ℂ) (b : RightBasis d s → ℂ),
    ∀ x y, ψ (mergedBasis x y) = a x * b y

def pureGenuineMultipartite {n : ℕ} {d : Fin n → ℕ} (ψ : PartyBasis d → ℂ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ¬ factorsAcross ψ s

def nonzeroCutMinor {n : ℕ} {d : Fin n → ℕ} (ψ : PartyBasis d → ℂ) (s : Finset (Fin n)) : Prop :=
  ∃ (x₁ x₂ : LeftBasis d s) (y₁ y₂ : RightBasis d s),
    ψ (mergedBasis x₁ y₁)*ψ (mergedBasis x₂ y₂) ≠
      ψ (mergedBasis x₁ y₂)*ψ (mergedBasis x₂ y₁)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ) (ψ : PartyBasis d → ℂ),
    2 ≤ n → (∀ i, 0 < d i) → (∑ x, Complex.normSq (ψ x))=1 →
    (pureGenuineMultipartite ψ ↔
      ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → nonzeroCutMinor ψ s)
