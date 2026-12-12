import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let isRootPrefix := fun (K : Type) [Field K] (n k : ℕ)
        (G U : Matrix (Fin n) (Fin n) K) =>
      (∀ i j : Fin n, j < i ∨ k ≤ j.val → U i j = 0) ∧ U.transpose * G * U = 0
    let prefixCount := fun (K : Type) [Field K] (n k : ℕ)
        (G : Matrix (Fin n) (Fin n) K) (r : ℕ) =>
      Nat.card {U : Matrix (Fin n) (Fin n) K // isRootPrefix K n k G U ∧ U.rank = r}
    (∀ (K : Type) [Field K] [Fintype K] (n : ℕ)
        (G : Matrix (Fin n) (Fin n) K),
      G.transpose = G → G.det ≠ 0 →
      let V := Fin n → K
      let M := Matrix (Fin n) (Fin n) K
      let q := Fintype.card K
      let pair := fun x y : V => dotProduct x (G.mulVec y)
      let goodPrefix := fun (k : ℕ) (U : M) => isRootPrefix K n k G U
      let allowed := fun (k : ℕ) (U : M) (x : V) =>
        (∀ i : Fin n, k < i.val → x i = 0) ∧
        (∀ j : Fin n, j.val < k → pair (fun i => U i j) x = 0)
      let extensionCount := fun (k : ℕ) (U : M) =>
        Nat.card {x : V // allowed k U x ∧ pair x x = 0}
      let isBasis := fun (k : ℕ) (U : M) (t : ℕ) (f : (Fin t → K) →ₗ[K] V) =>
        Function.Injective f ∧ (∀ x : V, allowed k U x ↔ ∃ y : Fin t → K, f y = x)
      let basisGram (t : ℕ) (f : (Fin t → K) →ₗ[K] V) : Matrix (Fin t) (Fin t) K :=
        let basisVector := fun i j : Fin t => if j = i then (1 : K) else 0
        fun i j => pair (f (basisVector i)) (f (basisVector j))
      let count := prefixCount K n
      count 0 G 0 = 1 ∧ (∀ r : ℕ, count 0 G (r + 1) = 0) ∧
      (∀ k : ℕ, k ≤ n → count k G 0 = 1) ∧
      (∀ k r : ℕ, k < n →
        count (k + 1) G (r + 1) =
          q ^ (r + 1) * count k G (r + 1) +
            Finset.sum (Finset.univ.filter (fun U : M => goodPrefix k U ∧ U.rank = r))
              (fun U => extensionCount k U - q ^ r)) ∧
      (∀ (k : ℕ) (U : M), k < n → goodPrefix k U →
        (∃ (t : ℕ) (f : (Fin t → K) →ₗ[K] V), isBasis k U t f) ∧
        ∀ (t : ℕ) (f : (Fin t → K) →ₗ[K] V), isBasis k U t f →
          let d := (basisGram t f).rank
          let split := ∃ s : (Fin (t - d + d / 2) → K) →ₗ[K] (Fin t → K),
            Function.Injective s ∧ ∀ a b, pair (f (s a)) (f (s b)) = 0
          extensionCount k U =
            if (2 : K) = 0 then
              if ∀ x : Fin t → K, pair (f x) (f x) = 0 then q ^ t else q ^ (t - 1)
            else if d = 0 then q ^ t
            else if d % 2 = 1 then q ^ (t - 1)
            else
              let correction := (q - 1) * q ^ (t - d + d / 2 - 1)
              if split then q ^ (t - 1) + correction else q ^ (t - 1) - correction) ∧
      (∀ (k : ℕ) (U : M), k + 1 = n → goodPrefix k U →
        let r := U.rank
        let d := n - 2 * r
        let ambientSplit := ∃ s : (Fin (n / 2) → K) →ₗ[K] V,
          Function.Injective s ∧ ∀ a b, pair (s a) (s b) = 0
        let isCharacteristicVector := fun c : V => ∀ x : V, pair c x ^ 2 = pair x x
        let containsCharacteristicVector := ∃ y : V, isCharacteristicVector (U.mulVec y)
        (∀ (t : ℕ) (f : (Fin t → K) →ₗ[K] V), isBasis k U t f →
          t = n - r ∧ (basisGram t f).rank = d) ∧
        ((2 : K) = 0 → ∃! c : V, isCharacteristicVector c) ∧
        extensionCount k U =
          if (2 : K) = 0 then
            if containsCharacteristicVector then q ^ (n - r) else q ^ (n - r - 1)
          else if d = 0 then q ^ r
          else if d % 2 = 1 then q ^ (n - r - 1)
          else
            let correction := (q - 1) * q ^ (r + d / 2 - 1)
            if ambientSplit then q ^ (n - r - 1) + correction
            else q ^ (n - r - 1) - correction)) ∧
    (∃ G H P : Matrix (Fin 2) (Fin 2) (ZMod 3),
      G.transpose = G ∧ H.transpose = H ∧ G.det ≠ 0 ∧ H.det ≠ 0 ∧ P.det ≠ 0 ∧
      P.transpose * G * P = H ∧
      prefixCount (ZMod 3) 2 2 G 1 ≠ prefixCount (ZMod 3) 2 2 H 1)
