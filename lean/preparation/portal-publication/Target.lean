import Mathlib

open Matrix

-- Source §1: Minkowski product x·y = x⁰y⁰ - x¹y¹ - x²y² - x³y³.
def mdot (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

-- Source §1: V₊ = {x ∈ ℝ⁴ : x⁰ ≥ 0, x² ≥ 0}.
def Vplus (x : Fin 4 → ℝ) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ mdot x x

def eta : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

-- SO⁺(1,3).
def SOplus : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {Λ | Λᵀ * eta * Λ = eta ∧ Λ.det = 1 ∧ 0 < Λ 0 0}

-- Source §1: parity 𝒫x = (x⁰,-x¹,-x²,-x³).
def parity (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then x μ else -x μ

def parityEv {m : ℕ} (e : Fin m → Fin 4 → ℝ) : Fin m → Fin 4 → ℝ :=
  fun i => parity (e i)

def act {m : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin m))
    (e : Fin m → Fin 4 → ℝ) : Fin m → Fin 4 → ℝ :=
  fun i => Λ *ᵥ e (σ i)

-- Source §1: chirality.
def chiralWrt {m : ℕ} (H : Set (Equiv.Perm (Fin m))) (e : Fin m → Fin 4 → ℝ) : Prop :=
  ∀ Λ ∈ SOplus, ∀ σ ∈ H, act Λ σ e ≠ parityEv e

-- S₂(pq) × S₂(ab) on slots (p,q,a,b) = (0,1,2,3).
def pairPerms : Set (Equiv.Perm (Fin 4)) :=
  {σ | ∀ i : Fin 4, ((σ i : ℕ) < 2 ↔ (i : ℕ) < 2)}

def allEvents : Set (Fin 4 → Fin 4 → ℝ) :=
  {e | ∀ i, Vplus (e i)}

-- Ω_coll.
def collEvents : Set (Fin 4 → Fin 4 → ℝ) :=
  {e | e ∈ allEvents ∧ mdot (e 0) (e 0) * mdot (e 1) (e 1) < (mdot (e 0) (e 1)) ^ 2}

-- G-invariance and parity oddness on Ω, for a variable with values in a ring R.
def invOdd {R : Type} [Neg R] (Ω : Set (Fin 4 → Fin 4 → ℝ))
    (f : (Fin 4 → Fin 4 → ℝ) → R) : Prop :=
  (∀ e ∈ Ω, ∀ Λ ∈ SOplus, ∀ σ ∈ pairPerms, f (act Λ σ e) = f e) ∧
  (∀ e ∈ Ω, f (parityEv e) = -f e)

def scalarStatement (Ω : Set (Fin 4 → Fin 4 → ℝ)) : Prop :=
  -- a continuous invariant parity-odd complex scalar vanishes on some chiral event
  (∀ f : (Fin 4 → Fin 4 → ℝ) → ℂ, ContinuousOn f Ω → invOdd Ω f →
      ∃ e ∈ Ω, chiralWrt pairPerms e ∧ f e = 0) ∧
  -- without continuity, one invariant parity-odd real variable is sufficient
  (∃ f : (Fin 4 → Fin 4 → ℝ) → ℝ, invOdd Ω f ∧
      ∀ e ∈ Ω, chiralWrt pairPerms e → f e ≠ 0)

def wishpool_target_prop : Prop :=
  scalarStatement allEvents ∧ scalarStatement collEvents
