-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Marker where

open import Reflection.Helpers.Term hiding (_>>=_; _<$>_)

private
  -- TODO: check vibe
  _>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
  nothing >>= f = nothing
  just x >>= f = f x

  -- TODO: check vibe
  _<$>_ : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
  f <$> x = x >>= λ y → just (f y)
  infixl 4 _<$>_

-- The marker. The marker is literally just the identity function, but
-- written surrounding rather than prefix. Unlike literally the identity
-- function, however, the marker is marked NOINLINE, so it will not
-- disappear without reduction.
-- TODO: check vibe
⌜_⌝ : ∀ {ℓ} {A : Set ℓ} → A → A
⌜ x ⌝ = x
{-# NOINLINE ⌜_⌝ #-}

-- A placeholder for terms that should be turned into metavariables when
-- abstracting.
-- TODO: check vibe
¿? : ∀ {ℓ} {A : Set ℓ} {x : A} → A
¿? {x = x} = x
{-# NOINLINE ¿? #-}

-- Shift free variables by `base` and replace every marker by the newest
-- variable. For example, wrapping the result of
--   abstract-marker 1 (quoteTerm (f ⌜ x ⌝ (λ _ → ⌜ x ⌝)))
-- in a lambda yields λ e → f e (λ _ → e). Pattern lambdas return nothing.
-- TODO: check vibe
abstract-marker : Nat → Term → Maybe Term
abstract-marker base = go 0 where
  -- TODO: check vibe
  go  : Nat → Term → Maybe Term
  -- TODO: check vibe
  go* : Nat → List (Arg Term) → Maybe (List (Arg Term))

  go k (var j args) = var j' <$> go* k args where
    -- TODO: check vibe
    j' : Nat
    j' with j < k
    ... | false = base + j
    ... | true = j
  go k (con c args) = con c <$> go* k args
  go k (def f args) with f
  ... | quote ⌜_⌝ = just (var k [])
  -- ^ This is the first interesting case. Any application of the marker
  -- gets replaced with the 'k'th variable. Initially k = 0, so this is
  -- the variable bound by the lambda. But as we encounter further
  -- binders, we must increment this, since the marked term gets farther
  -- and farther away in the context.
  ... | quote ¿? = just unknown
  ... | x = def f <$> go* k args
  go k (lam v (abs x t)) = lam v ∘ abs x <$> go (suc k) t
  go k (pat-lam cs args) = nothing
  go k (pi (arg i a) (abs x t)) = do
    t ← go (suc k) t
    a ← go k a
    just (pi (arg i a) (abs x t))
  go k (agda-sort s) with s
  ... | set t = agda-sort ∘ set <$> go k t
  ... | lit n = just (agda-sort (lit n))
  ... | prop t = agda-sort ∘ prop <$> go k t
  ... | propLit n = just (agda-sort (propLit n))
  ... | inf n = just (agda-sort (inf n))
  ... | unknown = just (agda-sort unknown)
  go k (lit l) = just (lit l)
  go k (meta m args) = meta m <$> go* k args
  go k unknown = just unknown

  go* k [] = just []
  go* k (arg i x ∷ xs) = do
    x ← go k x
    xs ← go* k xs
    just (arg i x ∷ xs)
-- END VIBE
