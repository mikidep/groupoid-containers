-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.Container.Reassoc where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Prelude.Reassoc

private
  -- TODO: check vibe
  length : ∀ {ℓ} {A : Type ℓ} {x y : A} → Ev x y → ℕ
  length nil = zero
  length (_ ∷ ps) = suc (length ps)

  -- TODO: check vibe
  refl-chain : ∀ {ℓ} {A : Type ℓ} {x : A} → ℕ → x ≡ x
  refl-chain zero = refl
  refl-chain (suc n) = refl ∙ refl-chain n

  -- TODO: check vibe
  collapse : ∀ {ℓ} {A : Type ℓ} {x : A} (n : ℕ) → refl-chain {x = x} n ≡ refl
  collapse zero = refl
  collapse (suc n) = sym (lUnit _) ∙ collapse n

-- Check that both normal forms are chains of reflexivities, then erase them.
-- TODO: check vibe
reassoc-refl : ∀ {ℓ} {A : Type ℓ} {x : A} (p q : Term x x)
  → nf p ≡ refl-chain (length (ncomps p))
  → nf q ≡ refl-chain (length (ncomps q))
  → embed p ≡ embed q
reassoc-refl p q p-refl q-refl = reassoc p q
  (p-refl ∙ collapse (length (ncomps p)) ∙ sym (q-refl ∙ collapse (length (ncomps q))))
-- END VIBE
