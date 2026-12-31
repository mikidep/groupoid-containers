-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.List where

open import Reflection.Helpers.TC

-- TODO: check vibe
pattern `List `A = def (quote List) (unknown h∷ `A v∷ [])

-- TODO: check vibe
pattern _`∷_ `x `xs = con (quote List._∷_) (unknown h∷ unknown h∷ `x v∷ `xs v∷ [])
-- TODO: check vibe
pattern `[] = con (quote List.[]) (unknown h∷ unknown h∷ [])

-- TODO: check vibe
pattern _`∷?_ `x `xs = con (quote List._∷_) (`x v∷ `xs v∷ [])
-- TODO: check vibe
pattern `[]? = con (quote List.[]) []

-- Use the ordinary constructor spine, without reconstructed parameters.
-- TODO: check vibe
quoteList : List Term → Term
quoteList = list-term

-- TODO: check vibe
unquoteList : Term → TC (List Term)
unquoteList = go 4096 where
  -- TODO: check vibe
  go : Nat → Term → TC (List Term)
  go zero _ = typeError [ strErr "unquoteList: list exceeds reduction limit" ]
  go (suc fuel) xs = withReconstructed true (reduce xs) >>= λ where
    (con (quote List.[]) _) → pure []
    (con (quote List._∷_) (arg _ _ ∷ arg _ _ ∷ arg _ x ∷ arg _ tail ∷ [])) → (x ∷_) <$> go fuel tail
    (x `∷? tail) → (x ∷_) <$> go fuel tail
    (meta m _) → blockOnMeta m
    t → typeError (strErr "unquoteList: expected a list, got " ∷ termErr t ∷ [])
-- END VIBE
