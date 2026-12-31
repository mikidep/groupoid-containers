-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Term where

open import Reflection.Helpers.Argument public
open import Cubical.Data.Empty.Base using (⊥)

-- TODO: check vibe
Args : Set
Args = List (Arg Term)

-- TODO: check vibe
pi-view : Term → Telescope × Term
pi-view (pi a (abs n b)) with pi-view b
... | tele , t = ((n , a) ∷ tele) , t
pi-view t = [] , t

-- TODO: check vibe
pi-impl-view : Term → Telescope × Term
pi-impl-view t@(pi (arg (arg-info visible _) _) _) = [] , t
pi-impl-view (pi a (abs n b)) with pi-impl-view b
... | tele , t = ((n , a) ∷ tele) , t
pi-impl-view t = [] , t

-- TODO: check vibe
unpi-view : Telescope → Term → Term
unpi-view []            k = k
unpi-view ((n , a) ∷ t) k = pi a (abs n (unpi-view t k))

-- TODO: check vibe
tel→lam : Telescope → Term → Term
tel→lam []                             t = t
tel→lam ((n , arg (arg-info v _) _) ∷ ts) t = lam v (abs n (tel→lam ts t))

{-
Turn a telescope into a list of arguments, with arguments of implicit Π
types recursively η-expanded to avoid implicit insertion woes.
Example:
  tel→args (a : {b : {c : C} → B} → A) = (λ {b} → a {λ {c} → b {c}})
-}
private
  -- Accumulate the spine as a function of the number of binders still
  -- to come, so both recursive calls are on immediate subterms.
  -- TODO: check vibe
  expand : Term → Nat → (Nat → Args) → Term
  expand (pi (arg (arg-info visible _) _) _) i spine = var i (spine 0)
  expand (pi (arg ai@(arg-info v _) a) (abs n b)) i spine =
    lam v (abs n (expand b (suc i) λ k →
      spine (suc k) ++ [ arg ai (expand a k (λ _ → [])) ]))
  expand _ i spine = var i (spine 0)

-- TODO: check vibe
tel→args : Nat → Telescope → List (Arg Term)
tel→args skip [] = []
tel→args skip ((_ , arg ai t) ∷ tel) =
  arg ai (expand t (skip + length tel) (λ _ → [])) ∷ tel→args skip tel

-- TODO: check vibe
tel→pats : Nat → Telescope → List (Arg Pattern)
tel→pats skip [] = []
tel→pats skip ((_ , arg ai _) ∷ tel) = arg ai (var (skip + length tel)) ∷ tel→pats skip tel

-- TODO: check vibe
list-term : List Term → Term
list-term []       = con (quote List.[]) []
list-term (x ∷ xs) = con (quote List._∷_) (argN x ∷ argN (list-term xs) ∷ [])

-- TODO: check vibe
list-pattern : List (Arg Pattern) → Pattern
list-pattern []       = con (quote List.[]) []
list-pattern (x ∷ xs) = con (quote List._∷_) (x ∷ argN (list-pattern xs) ∷ [])

-- Notation class for reflected syntax with a
-- notion of neutrals, for which application is cheap. This is used to
-- support the _##_ family of operators.
-- TODO: check vibe
record Has-neutrals {ℓ} (A : Set ℓ) : Set (ℓ-suc ℓ) where
  field
    -- TODO: check vibe
    neutral : A → Set ℓ
    -- TODO: check vibe
    applyⁿᵉ : (d : A) ⦃ _ : neutral d ⦄ (arg : List (Arg A)) → A

open Has-neutrals ⦃ ... ⦄ using (applyⁿᵉ) public

module _ {ℓ} {A : Set ℓ} ⦃ a : Has-neutrals A ⦄ (d : A) ⦃ _ : Has-neutrals.neutral a d ⦄ where
  infixl 20 _##_ _##ₙ_ _##ᵢ_ _##ₕ_

  -- Apply a neutral to an argument with specified information.
  -- TODO: check vibe
  _##_ : (arg : Arg A) → A
  _##_ x = Has-neutrals.applyⁿᵉ a d (x ∷ [])

  -- Apply a neutral to a visible argument.
  -- TODO: check vibe
  _##ₙ_ : (arg : A) → A
  _##ₙ_ x = _##_ (argN x)

  -- Apply a neutral to a hidden argument.
  -- TODO: check vibe
  _##ₕ_ : (arg : A) → A
  _##ₕ_ x = _##_ (argH x)

  -- Apply a neutral to an instance argument.
  -- TODO: check vibe
  _##ᵢ_ : (arg : A) → A
  _##ᵢ_ x = _##_ (argI x)

instance
  -- TODO: check vibe
  Has-neutrals-Term : Has-neutrals Term
  Has-neutrals-Term = record { neutral = neutral ; applyⁿᵉ = apply } where
    -- TODO: check vibe
    neutral : Term → Set
    neutral (def _ _)     = ⊤
    neutral (con _ _)     = ⊤
    neutral (meta _ _)    = ⊤
    neutral (var _ _)     = ⊤
    neutral (pat-lam _ _) = ⊤
    neutral _             = ⊥

    -- TODO: check vibe
    apply : (d : Term) ⦃ _ : neutral d ⦄ (arg : List (Arg Term)) → Term
    apply (def v as)      a = def v  (as ++ a)
    apply (con v as)      a = con v  (as ++ a)
    apply (meta m as)     a = meta m (as ++ a)
    apply (var v as)      a = var v  (as ++ a)
    apply (pat-lam cs as) a = pat-lam cs (as ++ a)
    apply (pi _ _)      ⦃ () ⦄ _
    apply (lam _ _)     ⦃ () ⦄ _
    apply (agda-sort _) ⦃ () ⦄ _

  -- TODO: check vibe
  Has-neutrals-Pattern : Has-neutrals Pattern
  Has-neutrals-Pattern = record { neutral = neutral ; applyⁿᵉ = apply } where
    -- TODO: check vibe
    neutral : Pattern → Set
    neutral (con _ _) = ⊤
    neutral _ = ⊥

    -- TODO: check vibe
    apply : (d : Pattern) ⦃ _ : neutral d ⦄ (arg : List (Arg Pattern)) → Pattern
    apply (con c ps) a = con c (ps ++ a)

-- TODO: check vibe
pattern con₀ v = con v []
-- TODO: check vibe
pattern def₀ v = def v []
-- TODO: check vibe
pattern var₀ v = var v []

-- Test whether a term is "hereditarily atomic", i.e. it is a head
-- application and all of its arguments are hereditarily atomic.
-- TODO: check vibe
is-atomic-tree? : Term → Bool
-- TODO: check vibe
is-atomic-args? : List (Arg Term) → Bool

is-atomic-tree? (var x args)  = is-atomic-args? args
is-atomic-tree? (con c args)  = is-atomic-args? args
is-atomic-tree? (def f args)  = is-atomic-args? args
is-atomic-tree? (meta m args) = is-atomic-args? args
is-atomic-tree? (lit l)       = true
{-# CATCHALL #-}
is-atomic-tree? _             = false

is-atomic-args? [] = true
is-atomic-args? (arg _ x ∷ xs) with is-atomic-tree? x
... | true  = is-atomic-args? xs
... | false = false
-- END VIBE
