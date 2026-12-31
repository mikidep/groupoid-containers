-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Variables where

open import Reflection.Helpers.TC
open import Reflection.Helpers.Equality using (same-term)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
import Cubical.Data.Vec.Base as V
open V using (Vec)

-- Assign a quoted Fin index to each distinct term in first-use order.
-- environment returns the quoted length and the corresponding Vec.
-- A snoc list lets us extend the environment without renumbering it.
-- TODO: check vibe
data Env {ℓ} (A : Set ℓ) : Nat → Set ℓ where
  -- TODO: check vibe
  [] : Env A zero
  -- TODO: check vibe
  _▷_ : ∀ {n} → Env A n → A → Env A (suc n)

-- TODO: check vibe
record Variables {a} (A : Set a) : Set a where
  constructor mk-variables
  field
    -- TODO: check vibe
    {nvars} : Nat
    -- We store the bindings in reverse order so that it's
    -- cheap to add a new one.
    -- TODO: check vibe
    bound : Env A nvars
    -- TODO: check vibe
    variables : Term → Maybe Term

open Variables

private variable
  -- TODO: check vibe
  a b : Level
  -- TODO: check vibe
  A : Set a
  -- TODO: check vibe
  n : Nat

-- TODO: check vibe
empty-vars : Variables A
empty-vars = mk-variables [] (λ _ → nothing)

private
  -- TODO: check vibe
  bind : Term → Term → (Term → Maybe Term) → Term → Maybe Term
  bind tm v lookup t with same-term tm t
  ... | true = just v
  ... | false = lookup t

  -- TODO: check vibe
  fzero' : ∀ {n} → Fin (suc n)
  fzero' = fzero

  -- TODO: check vibe
  fin-term : Nat → Term
  fin-term zero    = def (quote fzero') (unknown h∷ [])
  fin-term (suc n) = def (quote fsuc)   (unknown h∷ fin-term n v∷ [])

  -- TODO: check vibe
  env-rec : (Mot : Nat → Set b) →
          (∀ {n} → Mot n → A → Mot (suc n)) →
          Mot zero →
          Env A n → Mot n
  env-rec Mot _▷*_ []* []       = []*
  env-rec Mot _▷*_ []* (xs ▷ x) = env-rec (Mot ∘ suc) _▷*_ ([]* ▷* x) xs

  -- TODO: check vibe
  toVec : Env A n → Vec A n
  toVec {A = A} env = env-rec (Vec A) (λ xs x → x V.∷ xs) V.[] env

-- Get the variable associated with a term, binding a new
-- one as need be. Note that this returns the variable
-- as a quoted term!
-- TODO: check vibe
bind-var : Variables A → Term → TC (Term × Variables A)
bind-var vs tm with variables vs tm
... | just v = do
  pure (v , vs)
... | nothing = do
  a ← unquoteTC tm
  let v = fin-term (nvars vs)
  let vs' = mk-variables (bound vs ▷ a)
                         (bind tm v (variables vs))
  pure (v , vs')

-- TODO: check vibe
environment : Variables A → TC (Term × Term)
environment vs = do
  env ← quoteTC (toVec (bound vs))
  size ← quoteTC (nvars vs)
  pure (size , env)
-- END VIBE
