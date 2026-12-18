open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Base as W using (WildCat)
open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base

module Cubical.LU2C.Pseudofunctor.NatTrans.Path 
  {ℓC ℓC' ℓD ℓD' : Level}
  where

module _
  {C : WildCat ℓC ℓC'} {D : WildCat ℓD ℓD'} 
  {isGpdHomD : ∀ {x y} → isGroupoid (D W.[ x , y ])}
  {F G : WildFunctor C D}
  where
  open import Cubical.Foundations.HLevels

  open IsPseudonat

  isPropIsPseudonat : {α : WildNatTrans _ _ F G} → isProp (IsPseudonat α)
  isPropIsPseudonat is₁ is₂ i .N-hom-id {x} = aux i
    where
    aux : is₁ .N-hom-id {x} ≡ is₂ .N-hom-id
    aux = isGpdHomD _ _ _ _ (is₁ .N-hom-id) (is₂ .N-hom-id)
  isPropIsPseudonat is₁ is₂ i .N-hom-seq f g = aux i
    where
    aux : is₁ .N-hom-seq f g ≡ is₂ .N-hom-seq f g
    aux = isGpdHomD _ _ _ _ (is₁ .N-hom-seq f g) (is₂ .N-hom-seq f g)

module _ 
  {C : LU2C ℓC ℓC'} {D : LU2C ℓD ℓD'} 
  {F G : Pseudofunctor C D} where

  open import Cubical.Data.Sigma.Properties
  open import Cubical.Foundations.Equiv
  open import Cubical.WildCat.AsLU2C.Instances
  private module C = LU2C C
  private module D = LU2C D
  open Not2C D

  import Cubical.WildCat.AsLU2C.Functor.Notation as NotF
  open NotF (Pseudofunctor.str F) using (F₀; F₁; F₂)
  open NotF (Pseudofunctor.str G) using () renaming 
    ( F₀ to G₀
    ; F₁ to G₁
    ; F₂ to G₂
    )

  open WildNatTrans

  -- BEGIN VIBE
  opaque
    -- TODO: check vibe
    PseudonatTrans≡ : {α β : PseudonatTrans F G}
      (N-ob≡ : fst α .N-ob ≡ fst β .N-ob)
      (N-hom≡ : ∀ {x y} (f : C.Hom[ x , y ]) →
        PathP (λ i → F₁ f ⋆ N-ob≡ i _ ≡ N-ob≡ i _ ⋆ G₁ f)
          (fst α .N-hom f) (fst β .N-hom f))
      → α ≡ β
    PseudonatTrans≡ N-ob≡ N-hom≡ = Σ≡Prop
      (λ _ → isPropIsPseudonat {isGpdHomD = D.isGpdHom})
      (makeNatTransPath N-ob≡ N-hom≡)

    -- TODO: check vibe
    PseudonatTrans□ :
      {α β γ δ : PseudonatTrans F G}
      {p : α ≡ β}
      {q : γ ≡ δ}
      {r : α ≡ γ}
      {s : β ≡ δ}
      → (ob□ : Square
        (cong N-ob (cong fst p))
        (cong N-ob (cong fst q))
        (cong N-ob (cong fst r))
        (cong N-ob (cong fst s)))
      → Square p q r s
    PseudonatTrans□ ob□ = ΣSquareProp
      (λ _ → isPropIsPseudonat {isGpdHomD = D.isGpdHom})
      (natTransSquareGpdHom D.isGpdHom ob□)
      where
      open import Prelude.Square

    -- TODO: check vibe
    isGroupoidPseudonatTrans : isGroupoid (PseudonatTrans F G)
    isGroupoidPseudonatTrans = isGroupoidΣ
      (isGroupoidWildNatTransGpdHom D.isGpdHom)
      λ _ → isProp→isOfHLevelSuc 2 (isPropIsPseudonat {isGpdHomD = D.isGpdHom})
      where
      open import Cubical.Foundations.HLevels
  -- END VIBE
