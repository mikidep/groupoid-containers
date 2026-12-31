-- BEGIN VIBE
module Reflection.HelpersTests where

open import Reflection.Helpers
open import Cubical.Foundations.Prelude using (_≡_; refl)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.Vec.Base using (Vec) renaming ([] to []ᵥ; _∷_ to _∷ᵥ_)

-- TODO: check vibe
_ : it suc ≡ Term.con (quote suc) []
_ = refl

-- TODO: check vibe
_ : itₙ _+_ (var₀ 1) (var₀ 0) ≡ def (quote _+_) (var₀ 1 v∷ var₀ 0 v∷ [])
_ = refl

-- TODO: check vibe
_ : apply-abs (abs "x" (vlam "y" (var₀ 1))) (var₀ 0) ≡ vlam "y" (var₀ 1)
_ = refl

-- TODO: check vibe
_ : pi-apply (pi (argN unknown) (abs "x" (var₀ 0))) [ argN (var₀ 4) ] ≡ just (var₀ 4)
_ = refl

-- TODO: check vibe
_ : abstract-marker 1 (vlam "y" (def₀ (quote ⌜_⌝) ##ₙ var₀ 0)) ≡ just (vlam "y" (var₀ 1))
_ = refl

-- TODO: check vibe
record Box (A : Set) : Set where
  no-eta-equality
  constructor box
  field value : A
        run : A → A

-- TODO: check vibe
_ : `constructor Box ≡ Term.con (quote box) []
_ = refl

-- TODO: check vibe
unquoteDecl wrap = declare-copattern wrap (λ (n : Nat) → box n suc)

-- TODO: check vibe
_ : Box.run (wrap 2) (Box.value (wrap 3)) ≡ 4
_ = refl

macro
  -- TODO: check vibe
  boundary! : Term → TC ⊤
  boundary! hole = do
    just (x , y) ← get-boundary =<< inferType hole
      where nothing → typeError [ strErr "Expected a path" ]
    unify x y
    unify hole “refl”

  -- TODO: check vibe
  roundtrip! : Term → Term → TC ⊤
  roundtrip! xs hole = do
    ts ← unquoteList xs
    unify hole (quoteList ts)

  -- TODO: check vibe
  env! : Term → TC ⊤
  env! hole = do
    x , vs ← bind-var (empty-vars {A = Nat}) (lit (nat 4))
    y , vs ← bind-var vs (lit (nat 7))
    z , vs ← bind-var vs (lit (nat 4))
    size , env ← environment vs
    unify size (lit (nat 2))
    unify hole (con₀ (quote _,_) ##ₙ z ##ₙ env)

-- TODO: check vibe
_ : (n : Nat) → n ≡ n
_ = λ n → boundary!

-- TODO: check vibe
_ : roundtrip! (1 ∷ 2 ∷ []) ≡ (1 ∷ 2 ∷ [])
_ = refl

-- TODO: check vibe
sample : Fin 2 × Vec Nat 2
sample = env!

-- TODO: check vibe
_ : sample ≡ (fzero , 4 ∷ᵥ 7 ∷ᵥ []ᵥ)
_ = refl
-- TODO: check vibe
_ : lookup-tm (Subst._∷_ (var₀ 7) ids) 0 ≡ var₀ 7
_ = refl

-- TODO: check vibe
_ : apply-tm (vlam "x" (var 0 [ argN (var₀ 1) ])) (argN (vlam "y" (var₀ 0))) ≡ var₀ 0
_ = refl

-- TODO: check vibe
_ : raise 1 (clause [ "a" , argN (var₀ 0) ] [ argN (dot (var₀ 1)) ] (var₀ 0))
  ≡ clause [ "a" , argN (var₀ 1) ] [ argN (dot (var₀ 2)) ] (var₀ 0)
_ = refl

-- TODO: check vibe
_ : tel→args 0 [ "f" , argN (pi (argH unknown) (abs "x" unknown)) ]
  ≡ [ argN (hlam "x" (var₀ 1 ##ₕ var₀ 0)) ]
_ = refl

-- TODO: check vibe
_ : hide (arg (arg-info visible (modality irrelevant quantity-0)) zero)
  ≡ arg (arg-info hidden (modality irrelevant quantity-0)) zero
_ = refl

-- TODO: check vibe
inspect-box : TC ⊤
inspect-box = do
  c ← get-constructor (quote box)
  2 ← pure (length (Constructor.con-arguments c))
    where _ → typeError [ strErr "Wrong constructor arity" ]
  false ← resetting (unifies? (lit (nat 0)) (lit (nat 1)))
    where true → typeError [ strErr "Unequal literals unified" ]
  pure tt

unquoteDecl = inspect-box

-- TODO: check vibe
copy : {A : Set} → Box A → Box A
unquoteDef copy = define-eta-expansion copy

-- TODO: check vibe
_ : Box.value (copy (wrap 5)) ≡ 5
_ = refl
-- END VIBE
