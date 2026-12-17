open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Functor

module Cubical.WildCat.Monoidal.Functor.Base
  {ℓC ℓC' ℓD ℓD' : Level}
  where

module _
  (C : MonoidalWildCat ℓC ℓC')
  (D : MonoidalWildCat ℓD ℓD') where

  private
    module C = MonoidalWildCat C
    module D = MonoidalWildCat D

  open import Cubical.WildCat.Monoidal.Functor.Definition.IsMonoidal C.mStr D.mStr

  -- BEGIN VIBE
  -- TODO: check vibe
  MonoidalFunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD'))
  MonoidalFunctor = Σ _ IsMonoidal

  -- TODO: check vibe
  StrongMonoidalFunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD'))
  StrongMonoidalFunctor = Σ _ IsStrongMonoidal

module _
  {C : MonoidalWildCat ℓC ℓC'}
  {D : MonoidalWildCat ℓD ℓD'} where
  private module C = MonoidalWildCat C
  private module D = MonoidalWildCat D
  open import Cubical.WildCat.Monoidal.Functor.Definition.IsMonoidal C.mStr D.mStr

  module MonoidalFunctor (F : MonoidalFunctor C D) where
    -- TODO: check vibe
    isMonoidal = F .snd
    open WildFunctor (F .fst) public
    open IsMonoidal (F .fst) isMonoidal public

  module StrongMonoidalFunctor (F : StrongMonoidalFunctor C D) where
    -- TODO: check vibe
    isStrongMonoidal = F .snd
    open WildFunctor (F .fst) public
    open IsStrongMonoidal (F .fst) isStrongMonoidal public
  -- END VIBE
