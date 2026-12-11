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

  MonoidalFunctorΣ = Σ _ IsMonoidal
  opaque
    MonoidalFunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD'))
    MonoidalFunctor = MonoidalFunctorΣ

  StrongMonoidalFunctorΣ = Σ _ IsStrongMonoidal
  opaque
    StrongMonoidalFunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD'))
    StrongMonoidalFunctor = StrongMonoidalFunctorΣ

module _
  {C : MonoidalWildCat ℓC ℓC'}
  {D : MonoidalWildCat ℓD ℓD'} where

  opaque
    unfolding MonoidalFunctor
    foldMF : MonoidalFunctorΣ C D → MonoidalFunctor C D
    foldMF F = F
    unfoldMF : MonoidalFunctor C D → MonoidalFunctorΣ C D
    unfoldMF F = F

  module MonoidalFunctor (F : MonoidalFunctor C D) where
    open import Cubical.WildCat.Monoidal.Functor.Definition.IsMonoidal
    open Σ (unfoldMF F) renaming (fst to str; snd to isMonoidal) public
    open WildFunctor str public
    open IsMonoidal isMonoidal public

  opaque
    unfolding StrongMonoidalFunctor
    foldSMF : StrongMonoidalFunctorΣ C D → StrongMonoidalFunctor C D
    foldSMF F = F
    unfoldSMF : StrongMonoidalFunctor C D → StrongMonoidalFunctorΣ C D
    unfoldSMF F = F

  module StrongMonoidalFunctor (F : StrongMonoidalFunctor C D) where
    open import Cubical.WildCat.Monoidal.Functor.Definition.IsMonoidal
    open Σ (unfoldSMF F) renaming (fst to str; snd to isStrongMonoidal) public
    open WildFunctor str public
    open IsStrongMonoidal isStrongMonoidal public

