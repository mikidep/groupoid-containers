-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.TC where

open import Reflection.Helpers.Term public
open import Agda.Builtin.Reflection public using () renaming
  ( inferType to infer-type; checkType to check-type
  ; getType to get-type; getDefinition to get-definition
  ; extendContext to extend-context; inContext to in-context
  ; declareDef to declare; declarePostulate to declare-postulate
  ; defineFun to define-function; runSpeculative to run-speculative
  ; getInstances to get-instances; blockOnMeta to block-on-meta
  ; blockerMeta to blocker-meta; blockerAny to blocker-any; blockerAll to blocker-all
  )
open import Cubical.Foundations.Prelude using (PathP; refl; _≡_)

-- TODO: check vibe
under-abs : ∀ {ℓ} {A : Set ℓ} → Term → TC A → TC A
under-abs (lam v (abs nm _)) m = extendContext nm (arg (arginfo v) unknown) m
under-abs (pi a (abs nm _))  m = extendContext nm a m
under-abs _ m = m

-- TODO: check vibe
extend-context* : ∀ {a} {A : Set a} → Telescope → TC A → TC A
extend-context* [] a = a
extend-context* ((nm , tm) ∷ xs) a = extendContext nm tm (extend-context* xs a)

-- TODO: check vibe
record New-meta : Set where
  constructor mk-meta
  field
    -- TODO: check vibe
    new-meta : Meta
    -- TODO: check vibe
    new-term : Term
    ⦃ neu ⦄ : Has-neutrals.neutral Has-neutrals-Term new-term

-- TODO: check vibe
new-meta' : Term → TC New-meta
new-meta' ty = do
  tm@(meta mv _) ← newMeta ty
    where t → typeError (strErr "Expected a fresh meta, got " ∷ termErr t ∷ [])
  pure (mk-meta mv tm)

-- TODO: check vibe
new-meta = newMeta

-- TODO: check vibe
infer-hidden : Nat → Args → Args
infer-hidden zero    xs = xs
infer-hidden (suc n) xs = unknown h∷ infer-hidden n xs

-- TODO: check vibe
infer-tel : Telescope → Args
infer-tel tel = map (λ where (_ , arg ai _) → arg ai unknown) tel

-- TODO: check vibe
“refl” : Term
“refl” = def (quote refl) []

-- Run a TC computation and reset the state after. If the returned value
-- makes references to metas generated in the reset computation, you'll
-- probably get __IMPOSSIBLE__s!
-- TODO: check vibe
resetting : ∀ {ℓ} {A : Set ℓ} → TC A → TC A
resetting k = runSpeculative ((_, false) <$> k)

-- TODO: check vibe
unifies? : Term → Term → TC Bool
unifies? `x `y = runSpeculative ((unify `x `y >> pure (true , true)) <|> pure (false , false))

-- TODO: check vibe
checks? : Term → Term → TC (Maybe Term)
checks? tm tp = runSpeculative (checkType tm tp <&> (λ tm → (just tm , true)) <|> pure (nothing , false))

-- TODO: check vibe
all-metas-in : Term → List Blocker
all-metas-in tm = go tm [] where
  -- TODO: check vibe
  go  : Term → List Blocker → List Blocker
  -- TODO: check vibe
  go* : Args → List Blocker → List Blocker
  -- TODO: check vibe
  clauses : List Clause → List Blocker → List Blocker
  -- TODO: check vibe
  pats : List (Arg Pattern) → List Blocker → List Blocker
  -- TODO: check vibe
  telescope : Telescope → List Blocker → List Blocker

  go (var _ args)             acc = go* args acc
  go (con _ args)             acc = go* args acc
  go (def _ args)             acc = go* args acc
  go (lam _ (abs _ t))        acc = go t acc
  go (pat-lam cs args)        acc = clauses cs (go* args acc)
  go (pi (arg _ a) (abs _ b)) acc = go a (go b acc)
  go (agda-sort (set t))      acc = go t acc
  go (agda-sort (prop t))     acc = go t acc
  go (agda-sort s)            acc = acc
  go (lit l)                  acc = acc
  go (meta x args)            acc = go* args (blockerMeta x ∷ acc)
  go unknown                  acc = acc

  go* []             acc = acc
  go* (arg _ x ∷ xs) acc = go x (go* xs acc)

  clauses [] acc = acc
  clauses (clause tel ps t ∷ cs) acc = telescope tel (pats ps (go t (clauses cs acc)))
  clauses (absurd-clause tel ps ∷ cs) acc = telescope tel (pats ps (clauses cs acc))

  pats [] acc = acc
  pats (arg _ (dot t) ∷ ps) acc = go t (pats ps acc)
  pats (arg _ (con _ qs) ∷ ps) acc = pats qs (pats ps acc)
  pats (_ ∷ ps) acc = pats ps acc

  telescope [] acc = acc
  telescope ((_ , arg _ t) ∷ tel) acc = go t (telescope tel acc)

-- TODO: check vibe
wait-for-type : Term → TC Term
wait-for-type tm with all-metas-in tm
... | [] = pure tm
... | it = blockTC (blockerAll it)

-- TODO: check vibe
wait-just-a-bit : Term → TC Term
wait-just-a-bit (meta m _) = block-on-meta m
wait-just-a-bit tm = pure tm

-- TODO: check vibe
blocking-meta : Term → Maybe Blocker
-- TODO: check vibe
blocking-meta* : List (Arg Term) → Maybe Blocker

blocking-meta (var x as)       = nothing
blocking-meta (con c as)       = nothing
blocking-meta (def f as)       = blocking-meta* as
blocking-meta (lam v t)        = nothing
blocking-meta (pat-lam _ as)   = blocking-meta* as
blocking-meta (pi a (abs _ b)) = blocking-meta b
blocking-meta (agda-sort s)    = nothing
blocking-meta (lit l)          = nothing
blocking-meta (meta x _)       = just (blockerMeta x)
blocking-meta unknown          = nothing

blocking-meta* (arg (arg-info visible _)   tm ∷ _) = blocking-meta tm
blocking-meta* (arg (arg-info instance′ _) tm ∷ _) = blocking-meta tm
blocking-meta* (arg (arg-info hidden _)    tm ∷ as) = blocking-meta* as

blocking-meta* [] = nothing

-- TODO: check vibe
reduceB : Term → TC Term
reduceB tm = do
  tm' ← reduce tm
  case blocking-meta tm' of λ where
    (just b) → blockTC b
    nothing  → pure tm'

-- The first argument decides whether we want a PathP.
-- TODO: check vibe
unapply-path' : Bool → Term → TC (Maybe (Term × Term × Term))
unapply-path' dependent tm = reduce tm >>= λ where
  (meta m _) → blockOnMeta m
  (def (quote PathP) (arg _ ℓ ∷ arg _ family ∷ arg _ x ∷ arg _ y ∷ [])) →
    case dependent of λ where
      true → pure (just (family , x , y))
      false → do
        domain ← newMeta (agda-sort (set ℓ))
        unify tm (def (quote _≡_) (ℓ h∷ domain h∷ x v∷ y v∷ []))
        pure (just (domain , x , y))
  _ → pure nothing

-- TODO: check vibe
unapply-path unapply-pathp : Term → TC (Maybe (Term × Term × Term))
unapply-path = unapply-path' false
unapply-pathp = unapply-path' true

-- TODO: check vibe
get-boundary : Term → TC (Maybe (Term × Term))
get-boundary tm = unapply-path tm >>= λ where
  (just (_ , x , y)) → pure (just (x , y))
  nothing            → pure nothing

-- TODO: check vibe
debug! : ∀ {ℓ} {A : Set ℓ} → Term → TC A
debug! tm = typeError (strErr "[DEBUG]: " ∷ termErr tm ∷ [])

-- TODO: check vibe
quote-repr-macro : ∀ {ℓ} {A : Set ℓ} → A → Term →  TC ⊤
quote-repr-macro a hole = do
  tm ← quoteTC a
  repr ← quoteTC tm
  typeError $ strErr "The term\n  "
    ∷ termErr tm
    ∷ strErr "\nHas quoted representation\n  "
    ∷ termErr repr ∷ []

macro
  -- TODO: check vibe
  quote-repr! : ∀ {ℓ} {A : Set ℓ} → A → Term → TC ⊤
  quote-repr! a = quote-repr-macro a

-- TODO: check vibe
unify-loudly : Term → Term → TC ⊤
unify-loudly a b = do
  debugPrint "tactic" 50 $ termErr a ∷ strErr " =? " ∷ termErr b ∷ []
  unify a b
-- END VIBE
