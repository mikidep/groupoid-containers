open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal

module Cubical.WildCat.Monoidal.Base where

module _ (ℓ ℓ' : Level) where
  MonoidalWildCatΣ : Type (ℓ-suc (ℓ-max ℓ ℓ'))
  MonoidalWildCatΣ = Σ (WildCat ℓ ℓ') IsMonoidalWildCat
  opaque
    MonoidalWildCat : Type (ℓ-suc (ℓ-max ℓ ℓ'))
    MonoidalWildCat = MonoidalWildCatΣ

module _ {ℓ ℓ' : Level} where
  opaque
    unfolding MonoidalWildCat
    foldMC : MonoidalWildCatΣ ℓ ℓ' → MonoidalWildCat ℓ ℓ'
    foldMC C = C
    unfoldMC : MonoidalWildCat ℓ ℓ' → MonoidalWildCatΣ ℓ ℓ'
    unfoldMC C = C

module MonoidalWildCat {ℓ ℓ'} (C : MonoidalWildCat ℓ ℓ') where
  open Σ (unfoldMC C) 
    renaming (fst to str; snd to isMon) public
  open WildCat str public
  open IsMonoidalWildCat isMon public


