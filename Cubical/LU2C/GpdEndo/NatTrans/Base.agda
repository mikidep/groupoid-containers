open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Functor using (WildNatTrans)

module Cubical.LU2C.GpdEndo.NatTrans.Base (ℓ : Level) where

open import Prelude.Shapes using (Triangle; Hex)
open import Cubical.WildCat.AsLU2C.Instances

open import Cubical.LU2C.Base 
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.Instances.Groupoids ℓ

open import Cubical.WildCat.Base using (WildCat)
open NotHGpd

module _ {F G : GpdEndo} where
  private module F = GpdEndo F
  private module G = GpdEndo G

  open F using (F₀; F₁; F₂)
  open G using () renaming 
    ( F₀ to G₀
    ; F₁ to G₁
    ; F₂ to G₂
    )

  record IsGpdEndoTrans (α : WildNatTrans _ _ F.str G.str) 
    : Type (ℓ-suc ℓ) where
    open WildNatTrans α using ()
      renaming (N-ob to α₀; N-hom to α□)
    field
      N-hom-id : ∀ {x} 
        → α□ (id {x = x .fst}) 
          ∙ α₀ x ◃ G.F-id 
          ≡ F.F-id ▹ α₀ x 
      N-hom-seq : ∀ {x y z} 
        (f : WildCat.Hom[_,_] HGpdRaw x y)
        (g : WildCat.Hom[_,_] HGpdRaw y z)
        → α□ (f ⋆ g)
          ∙ α₀ x ◃ G.F-seq f g
          ≡ F.F-seq f g ▹ α₀ z
          ∙ F₁ f ◃ α□ g
          ∙ α□ f ▹ G₁ g

  record IsGpdEndoTransSquare (α : WildNatTrans _ _ F.str G.str) 
    : Type (ℓ-suc ℓ) where
    open WildNatTrans α using ()
      renaming (N-ob to α₀; N-hom to α□)
    field
      N-hom-id : ∀ {x} 
        → Square 
          (α□ (id {x = x .fst})) 
          refl 
          (F.F-id ▹ α₀ x) 
          (α₀ x ◃ G.F-id) 
      N-hom-seq : ∀ {x y z} 
        (f : WildCat.Hom[_,_] HGpdRaw x y)
        (g : WildCat.Hom[_,_] HGpdRaw y z)
        → Hex
          (α□ (f ⋆ g))
          (α₀ x ◃ G.F-seq f g)
          refl
          (F.F-seq f g ▹ α₀ z)
          (F₁ f ◃ α□ g)
          (α□ f ▹ G₁ g)
    
  module GpdEndoTransConv {α : WildNatTrans _ _ F.str G.str} where
    open WildNatTrans α using ()
      renaming (N-ob to α₀; N-hom to α□)
    open import Prelude.Square

    Square→N-hom-id : ∀ {x} 
      → Square 
        (α□ (id {x = x .fst}))  
        (F.F-id ▹ α₀ x)
        refl 
        (α₀ x ◃ G.F-id) 
      → α□ (id {x = x .fst}) 
        ∙ α₀ x ◃ G.F-id 
        ≡ F.F-id ▹ α₀ x 
    Square→N-hom-id {x} = PathP→compPathL∙∙

    -- BEGIN VIBE
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Prelude.ExtraGpdLaws using (∙l_)
    open import Reflection.Reassoc using (reassoc!)

    private
      -- TODO: check vibe
      seq-coherence : ∀ {x y z}
        (f : WildCat.Hom[_,_] HGpdRaw x y) (g : WildCat.Hom[_,_] HGpdRaw y z)
        → F.F-seq f g ▹ α₀ z
          ∙ refl
          ∙ F₁ f ◃ α□ g
          ∙ refl
          ∙ α□ f ▹ G₁ g
          ∙ refl
          ≡ F.F-seq f g ▹ α₀ z
          ∙ F₁ f ◃ α□ g
          ∙ α□ f ▹ G₁ g
      seq-coherence {x} {y} {z} f g = reassoc!

    -- TODO: check vibe
    fromStrict : IsGpdEndoTrans α → IsPseudonat {F = F.str} {G = G.str} α
    fromStrict strict .IsPseudonat.N-hom-id {x} =
      α□ (id {x = x .fst}) ∙ α₀ x ◃ G.F-id ∙ refl
          ≡⟨ ∙l sym (rUnit _) ⟩
      α□ (id {x = x .fst}) ∙ α₀ x ◃ G.F-id
          ≡⟨ IsGpdEndoTrans.N-hom-id strict {x} ⟩
      F.F-id ▹ α₀ x
          ≡⟨ rUnit _ ⟩
      F.F-id ▹ α₀ x ∙ refl
          ∎
    fromStrict strict .IsPseudonat.N-hom-seq {x} {y} {z} f g =
      IsGpdEndoTrans.N-hom-seq strict {x} {y} {z} f g
      ∙ sym (seq-coherence {x} {y} {z} f g)

    -- TODO: check vibe
    toStrict : IsPseudonat {F = F.str} {G = G.str} α → IsGpdEndoTrans α
    toStrict pseudo .IsGpdEndoTrans.N-hom-id {x} =
      α□ (id {x = x .fst}) ∙ α₀ x ◃ G.F-id
          ≡⟨ ∙l rUnit _ ⟩
      α□ (id {x = x .fst}) ∙ α₀ x ◃ G.F-id ∙ refl
          ≡⟨ IsPseudonat.N-hom-id pseudo {x} ⟩
      F.F-id ▹ α₀ x ∙ refl
          ≡⟨ sym (rUnit _) ⟩
      F.F-id ▹ α₀ x
          ∎
    toStrict pseudo .IsGpdEndoTrans.N-hom-seq {x} {y} {z} f g =
      IsPseudonat.N-hom-seq pseudo {x} {y} {z} f g
      ∙ seq-coherence {x} {y} {z} f g
    -- END VIBE

  module GpdEndoTrans (α : PseudonatTrans {C = HGpd} {HGpd} F G) where
    -- BEGIN VIBE
    opaque
      unfolding GpdEndo.str
      -- TODO: check vibe
      parts : Σ (WildNatTrans _ _ F.str G.str) IsPseudonat
      parts = transParts α
    open Σ parts using () renaming (fst to str) public
    -- END VIBE
    open WildNatTrans str public
    open GpdEndoTransConv {α = str}
    open IsGpdEndoTrans (toStrict (parts .snd)) public

  -- BEGIN VIBE
  opaque
    unfolding GpdEndo.str
    -- TODO: check vibe
    mkEndoTrans : (α : WildNatTrans _ _ F.str G.str) → IsPseudonat α → PseudonatTrans F G
    mkEndoTrans α laws = mkPseudonatTrans (α , laws)
  -- END VIBE

  -- BEGIN VIBE
  open import Cubical.Data.Sigma.Properties using (Σ≡Prop)

  opaque
    unfolding PseudonatTrans transParts GpdEndo.str GpdEndoTrans.parts
    -- TODO: check vibe
    endoTransPath : {α β : PseudonatTrans F G}
      → GpdEndoTrans.str α ≡ GpdEndoTrans.str β → α ≡ β
    endoTransPath {α} {β} p = Σ≡Prop
      (λ _ → isPropIsPseudonat {isGpdHomD = λ {x} {y} → HGpdIsGpdHom {a = x} {b = y}})
      {u = transParts α} {v = transParts β} p
  -- END VIBE

  GpdEndoTrans≡ = PseudonatTrans≡ {C = HGpd} {HGpd} {F = F} {G}
  GpdEndoTrans□ = PseudonatTrans□ {C = HGpd} {HGpd} {F = F} {G}
  isGroupoidGpdEndoTrans = isGroupoidPseudonatTrans {C = HGpd} {HGpd} {F = F} {G}

module _ (F G : GpdEndo) where
  GpdEndoTrans = PseudonatTrans {C = HGpd} {HGpd} F G


