-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Subst where

open import Reflection.Helpers.Term

-- TODO: check vibe
data Subst : Set where
  -- TODO: check vibe
  ids        : Subst
  -- TODO: check vibe
  _∷_        : Term → Subst → Subst
  -- TODO: check vibe
  wk         : Nat → Subst → Subst
  -- TODO: check vibe
  lift       : Nat → Subst → Subst
  -- TODO: check vibe
  strengthen : Nat → Subst → Subst

infixr 5 _∷_

-- TODO: check vibe
wkS : Nat → Subst → Subst
wkS zero ρ = ρ
wkS n (wk x ρ) = wk (n + x) ρ
wkS n ρ        = wk n ρ

-- TODO: check vibe
liftS : Nat → Subst → Subst
liftS zero ρ       = ρ
liftS n ids        = ids
liftS n (lift k ρ) = lift (n + k) ρ
liftS n ρ          = lift n ρ

-- TODO: check vibe
_++#_ : List Term → Subst → Subst
x ++# ρ = foldr (_∷_) ρ x
infix 15 _++#_

-- TODO: check vibe
raiseS : Nat → Subst
raiseS n = wk n ids

-- TODO: check vibe
raise-fromS : Nat → Nat → Subst
raise-fromS n k = liftS n $ raiseS k

private
  -- TODO: check vibe
  locals : Nat → List Term
  locals n = go n [] where
    -- TODO: check vibe
    go : Nat → List Term → List Term
    go zero xs = xs
    go (suc k) xs = go k (var k [] ∷ xs)

--            Γ, Δ ⊢ u : A
-- ---------------------------------
-- Γ, Δ ⊢ singletonS |Δ| u : Γ, A, Δ
-- TODO: check vibe
singletonS : Nat → Term → Subst
singletonS n u = locals n ++# (u ∷ raiseS n)

--           Γ, A, Δ ⊢ u : A
-- ----------------------------------
-- Γ, A, Δ ⊢ inplaceS |Δ| u : Γ, A, Δ
-- TODO: check vibe
inplaceS : Nat → Term → Subst
inplaceS n u = locals n ++# (u ∷ raiseS (suc n))

-- TODO: check vibe
record Has-subst {ℓ} (A : Set ℓ) : Set (ℓ-suc ℓ) where
  -- TODO: check vibe
  field applyS : Subst → A → A

open Has-subst ⦃ ... ⦄ using (applyS) public

-- TODO: check vibe
raise : ∀ {ℓ} {A : Set ℓ} ⦃ _ : Has-subst A ⦄ → Nat → A → A
raise n = applyS (raiseS n)

-- TODO: check vibe
raise* : ∀ {ℓ} {A : Set ℓ} ⦃ _ : Has-subst A ⦄ → Nat → List A → List A
raise* n = map (raise n)

-- TODO: check vibe
applyS* : ∀ {ℓ} {A : Set ℓ} ⦃ _ : Has-subst A ⦄ → Subst → List A → List A
applyS* ρ = map (applyS ρ)

instance
  -- TODO: check vibe
  Has-subst-Arg : ∀ {ℓ} {A : Set ℓ} ⦃ _ : Has-subst A ⦄ → Has-subst (Arg A)
  Has-subst-Arg .Has-subst.applyS ρ (arg ai x) = arg ai (applyS ρ x)

private
  -- Share the traversal between pure renaming and substitution. Only
  -- substitution can expose a β-redex; weakening is structural.
  module Walk {S : Set} (under : Nat → S → S) (on-var : S → Nat → Args → Term) where
    -- TODO: check vibe
    on-clause : S → Clause → Clause
    -- TODO: check vibe
    substitute : S → Term → Term
    -- TODO: check vibe
    on-args : S → Args → Args
    -- TODO: check vibe
    on-tel : S → Telescope → Telescope

    -- TODO: check vibe
    on-clauses : S → List Clause → List Clause
    -- TODO: check vibe
    subst-pats : S → List (Arg Pattern) → List (Arg Pattern)

    on-args ρ []             = []
    on-args ρ (arg ι x ∷ ls) = arg ι (substitute ρ x) ∷ on-args ρ ls

    substitute ρ (var i args)      = on-var ρ i (on-args ρ args)
    substitute ρ (con c args)      = con c $ on-args ρ args
    substitute ρ (def f args)      = def f $ on-args ρ args
    substitute ρ (meta x args)     = meta x $ on-args ρ args
    substitute ρ (pat-lam cs args) = pat-lam (on-clauses ρ cs) (on-args ρ args)
    substitute ρ (lam v (abs n b)) = lam v (abs n (substitute (under 1 ρ) b))
    substitute ρ (pi (arg ι a) (abs n b)) = pi (arg ι (substitute ρ a)) (abs n (substitute (under 1 ρ) b))
    substitute ρ (lit l) = (lit l)
    substitute ρ unknown = unknown
    substitute ρ (agda-sort s) with s
    ... | set t    = agda-sort (set (substitute ρ t))
    ... | lit n     = agda-sort (lit n)
    ... | prop t    = agda-sort (prop (substitute ρ t))
    ... | propLit n = agda-sort (propLit n)
    ... | inf n     = agda-sort (inf n)
    ... | unknown   = agda-sort unknown

    on-tel ρ []                    = []
    on-tel ρ ((x , arg ai t) ∷ xs) = (x , arg ai (substitute ρ t)) ∷ on-tel (under 1 ρ) xs

    on-clause σ (clause tel ps t) =
      let ρ = under (length tel) σ in
      clause (on-tel σ tel) (subst-pats ρ ps) (substitute ρ t)
    on-clause σ (absurd-clause tel ps) =
      absurd-clause (on-tel σ tel) (subst-pats (under (length tel) σ) ps)

    on-clauses ρ [] = []
    on-clauses ρ (c ∷ cs) = on-clause ρ c ∷ on-clauses ρ cs

    -- Dot patterns, unlike pattern variables, contain terms in the clause context.
    subst-pats ρ [] = []
    subst-pats ρ (arg ai (dot t) ∷ ps) = arg ai (dot (substitute ρ t)) ∷ subst-pats ρ ps
    subst-pats ρ (arg ai (con c qs) ∷ ps) = arg ai (con c (subst-pats ρ qs)) ∷ subst-pats ρ ps
    subst-pats ρ (p ∷ ps) = p ∷ subst-pats ρ ps

  -- TODO: check vibe
  shift : Nat → Term → Term
  shift n = Walk.substitute _+_ move 0 where
    -- TODO: check vibe
    move : Nat → Nat → Args → Term
    move depth i with i < depth
    ... | true = var i
    ... | false = var (i + n)

-- TODO: check vibe
lookup-tm : Subst → Nat → Term
lookup-tm ids i = var i []
lookup-tm (wk n ids) i = var (i + n) []
lookup-tm (wk n ρ) i = shift n (lookup-tm ρ i)
lookup-tm (x ∷ ρ) zero = x
lookup-tm (x ∷ ρ) (suc i) = lookup-tm ρ i
lookup-tm (strengthen n ρ) i with i < n
... | true  = unknown
... | false = lookup-tm ρ (i - n)
lookup-tm (lift n σ) i with i < n
... | true  = var i []
... | false = shift n (lookup-tm σ (i - n))

private
  -- TODO: check vibe
  apply-one : Nat → Term → Arg Term → Term

  -- TODO: check vibe
  apply-many : Nat → Term → Args → Term
  apply-many fuel tm [] = tm
  apply-many fuel tm (x ∷ xs) = apply-many fuel (apply-one fuel tm x) xs

  -- TODO: check vibe
  substitute : Nat → Subst → Term → Term
  substitute fuel ids t = t
  substitute fuel ρ t = Walk.substitute liftS (λ σ i → apply-many fuel (lookup-tm σ i)) ρ t

  apply-one fuel (var x args)      argu = var x (args ++ argu ∷ [])
  apply-one fuel (con c args)      argu = con c (args ++ argu ∷ [])
  apply-one fuel (def f args)      argu = def f (args ++ argu ∷ [])
  apply-one fuel (lam v (abs n t)) (arg ai u) with fuel
  ... | zero = def (quote idfun) (argN unknown ∷ argN (lam v (abs n t)) ∷ arg ai u ∷ [])
  ... | suc k = substitute k (u ∷ ids) t
  apply-one fuel (pat-lam cs args) argu = pat-lam cs (args ++ argu ∷ [])
  apply-one fuel (pi a b)          argu = pi a b
  apply-one fuel (agda-sort s)     argu = agda-sort s
  apply-one fuel (lit l)           argu = lit l
  apply-one fuel (meta x args)     argu = meta x (args ++ argu ∷ [])
  apply-one fuel unknown           argu = unknown

  -- On untyped syntax β-reduction need not terminate. At the limit,
  -- leave a residual application (via idfun) rather than invent a hole.
  -- TODO: check vibe
  FUEL : Nat
  FUEL = 256

-- TODO: check vibe
subst-tm : Subst → Term → Term
subst-tm = substitute FUEL

-- TODO: check vibe
apply-tm : Term → Arg Term → Term
apply-tm = apply-one FUEL

-- TODO: check vibe
apply-tm* : Term → Args → Term
apply-tm* = apply-many FUEL

open Walk liftS (λ ρ i → apply-tm* (lookup-tm ρ i)) public
  using () renaming (on-args to subst-tm*; on-tel to subst-tel; on-clause to subst-clause)

instance
  -- TODO: check vibe
  Has-subst-Term : Has-subst Term
  Has-subst-Term = record { applyS = subst-tm }

  -- TODO: check vibe
  Has-subst-Clause : Has-subst Clause
  Has-subst-Clause = record { applyS = subst-clause }

  -- TODO: check vibe
  Has-subst-Args : Has-subst (List (Arg Term))
  Has-subst-Args = record { applyS = subst-tm* }

  -- TODO: check vibe
  Has-subst-Telescope : Has-subst Telescope
  Has-subst-Telescope = record { applyS = subst-tel }

  -- TODO: check vibe
  Has-subst-Abs : ∀ {ℓ} {A : Set ℓ} ⦃ _ : Has-subst A ⦄ → Has-subst (Abs A)
  Has-subst-Abs = record { applyS = λ where rho (abs nm a) → abs nm (applyS (liftS 1 rho) a) }

-- TODO: check vibe
apply-abs : ∀ {ℓ} {A : Set ℓ} ⦃ _ : Has-subst A ⦄ → Abs A → Term → A
apply-abs (abs _ x) a = applyS (a ∷ ids) x

-- TODO: check vibe
_<#>_ : Term → Arg Term → Term
f <#> x = apply-tm f x

infixl 7 _<#>_

-- TODO: check vibe
pi-apply : Term → List (Arg Term) → Maybe Term
pi-apply ty as = go ty as ids where
  -- TODO: check vibe
  go : Term → List (Arg Term) → Subst → Maybe Term
  go (pi (arg _ x) (abs n y)) (arg _ a ∷ as) s = go y as (a ∷ s)
  go _ (_ ∷ as) s = nothing
  go t [] s = just (subst-tm s t)

-- TODO: check vibe
pi-applyTC : Term → List (Arg Term) → TC Term
pi-applyTC f x with pi-apply f x
pi-applyTC f x | just r  = pure r
pi-applyTC f _ | nothing =
  typeError (strErr "Failed to apply type " ∷ termErr f ∷ [])
-- END VIBE
