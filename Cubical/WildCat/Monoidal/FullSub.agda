open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.FullSub
open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal

module Cubical.WildCat.Monoidal.FullSub 
  {ℓ ℓ' : _} (C : MonoidalWildCat ℓ ℓ') where

private variable ℓ'' : Level

private module C = MonoidalWildCat C
open C using () renaming (ob to C₀)

record isMonPred (P : ℙ {ℓ = ℓ''} C₀) : Type (ℓ-max ℓ ℓ'') where
  open C
  open WildFunctor
  private _⊗₀_ = curry (_⊗_ .F-ob)  
  field
    P𝟙 : P 𝟙
    P⊗ : {x y : C₀} → P x → P y → P (x ⊗₀ y) 
    
module _ (P : ℙ {ℓ = ℓ''} C₀) (isMonP : isMonPred P) where
  open isMonPred isMonP
  open WildFunctor
  open WildNatTrans
  open WildNatIso
  open wildIsIso
  
  -- Could be defined as a smarter construction without
  -- introducing extra paths? Perhaps...

  -- BEGIN VIBE
  opaque
    unfolding Cubical.WildCat.FullSub.⟨_⟩
    -- TODO: check vibe
    isMonFullSub : IsMonoidalWildCat (FullSubWildCat (C .fst) P)
    isMonFullSub = record where
      mStr = record where
        _⊗_ = record where
          F-ob ((x , isx) , (y , isy)) = C._⊗_ .F-ob (x , y) , P⊗ isx isy
          F-hom = C._⊗_ .F-hom
          F-id = C._⊗_ .F-id
          F-seq = C._⊗_ .F-seq
        𝟙 = C.𝟙 , P𝟙
        ⊗assoc = record where
          trans = record where
            N-ob ((x , _) , (y , _) , (z , _)) = C.⊗assoc .trans .N-ob (x , y , z)
            N-hom = C.⊗assoc .trans .N-hom
          isIs ((x , _) , (y , _) , (z , _)) = record where
            inv' = C.⊗assoc .isIs (x , y , z) .inv'
            sect = C.⊗assoc .isIs (x , y , z) .sect
            retr = C.⊗assoc .isIs (x , y , z) .retr
        ⊗lUnit = record where
          trans = record where
            N-ob (x , _) = C.⊗lUnit .trans .N-ob x
            N-hom = C.⊗lUnit .trans .N-hom
          isIs (x , _) = record where
            inv' = C.⊗lUnit .isIs x .inv'
            sect = C.⊗lUnit .isIs x .sect
            retr = C.⊗lUnit .isIs x .retr
        ⊗rUnit = record where
          trans = record where
            N-ob (x , _) = C.⊗rUnit .trans .N-ob x
            N-hom = C.⊗rUnit .trans .N-hom
          isIs (x , _) = record where
            inv' = C.⊗rUnit .isIs x .inv'
            sect = C.⊗rUnit .isIs x .sect
            retr = C.⊗rUnit .isIs x .retr
      ⊗triangle = makeNatTransPath
        (λ { i ((x , _) , (y , _)) → C.⊗triangle i .N-ob (x , y) })
        λ f i → C.⊗triangle i .N-hom f
      ⊗pentagon = makeNatTransPath
        (λ { i ((x , _) , (y , _) , (z , _) , (w , _)) → C.⊗pentagon i .N-ob (x , y , z , w) })
        λ f i → C.⊗pentagon i .N-hom f

  MonFullSub : MonoidalWildCat _ _
  MonFullSub = record where
    fst = FullSubWildCat (C .fst) P
    -- END VIBE
    snd = isMonFullSub
