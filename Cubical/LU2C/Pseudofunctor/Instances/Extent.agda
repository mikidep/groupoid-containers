open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Container.GpdCont
open import Cubical.Container.Constructions as CC

open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Instances.GpdCont
open import Cubical.LU2C.Instances.GpdEndo ℓ-zero
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero

module Cubical.LU2C.Pseudofunctor.Instances.Extent where

open import Cubical.WildCat.Functor
open import Cubical.Foundations.HLevels

-- open WildFunctor
open CC.Extent

Ext-ob : GpdCont → GpdEndo
Ext-ob F = foldEF record where
  private module F = GpdCont F
  open F using (S; P; isGpdS; isGpdP)
  fst = record where
    F-ob (X , isGpdX) = record where
      fst = ⟦ F.str ⟧₀ X
      snd = isGpd⟦-⟧₀ F.isGpdCont isGpdX
    F-hom = ⟦ F.str ⟧₁
    F-id = refl
    F-seq f g = refl
  snd = record where
    F-IdL f = refl
    F-IdR f = refl
    F-Assoc f g h = refl

module _ {F G : GpdCont} (α : F ⇒ G) where
  private module F = GpdCont F
  private module G = GpdCont G
  open G using () renaming 
    ( S to S′
    ; P to P′
    )
  open _⇒_ α
    
  open import Prelude.Utils
  open import Prelude.ExtraGpdLaws

  -- open import Cubical.LU2C.Pseudofunctor using (unfoldF)
  -- opaque
  --   unfolding GpdEndo.str unfoldF foldEF

  Ext-hom : GpdEndoTrans (Ext-ob F) (Ext-ob G)
  Ext-hom = foldET pack
    where
    open WildNatTrans
    open GpdEndo using (str)
    opaque
      unfolding foldEF
      pack : Σ (WildNatTrans _ _ (str (Ext-ob F)) (str (Ext-ob G))) IsGpdEndoTrans
      pack .fst .N-ob (X , _) (s , px) = σ s , π s » px
      pack .fst .N-hom f = refl
      pack .snd = record where
        N-hom-id {x} = sym (lUnit _)
        N-hom-seq f g = ∙l lUnit _ 

-- open import Cubical.LU2C.Pseudofunctor
-- open Pseudofunctor using (str; isPseudofunctor)
-- open import Cubical.WildCat.Functor using (WildFunctor)
-- open import Cubical.WildCat.NaturalTransformation.Base
-- using () renaming (makeNatTransPath to WNatTrans≡)
-- open WildFunctor
-- open IsPseudofunctor
-- open import Cubical.Foundations.Path

open import Cubical.LU2C.Base using (foldC)
opaque
  unfolding foldC GpdCont

  Extent : Pseudofunctor GpdContLU2C GpdEndoLU2C
  Extent = foldF record where
    fst = record  where
      F-ob = Ext-ob
      F-hom = Ext-hom
      F-id = ?
      F-seq = ?
    snd = ?

-- Extent .str .F-ob = Ext-ob
-- Extent .str .F-hom = Ext-hom
-- Extent .str .F-id = CPsh.PseudonatTrans≡ (WNatTrans≡ refl (λ _ → refl))
-- Extent .str .F-seq _ _ = CPsh.PseudonatTrans≡ (WNatTrans≡ refl (λ _ → lUnit refl))
-- Extent .isPseudofunctor .F-IdL = PathP→compPathL (CPsh.PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl))
-- Extent .isPseudofunctor .F-IdR = PathP→compPathL (CPsh.PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl))
-- Extent .isPseudofunctor .F-Assoc = CPsh.PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl)
--
-- module _ {F G : GpdCont} (α : F ⇒ G) where
-- open GpdCont F
-- open GpdCont G using ()
--   renaming (
--     S to S′
--   ; P to P′
--   )
--
-- open import Cubical.Foundations.Isomorphism
-- open import Cubical.WildCat.Functor using (WildNatTrans)
-- open Iso
-- open WildNatTrans
-- open import Cubical.Foundations.HLevels
-- open import Cubical.Foundations.Structure using (⟨_⟩)
--
-- open Copresheaf (Ext-ob F)
--   using ()
--   renaming (
--     F₀ to ⟦F⟧;
--     F₁ to ⟦F⟧₁
--   )
-- open Copresheaf (Ext-ob G)
--   using ()
--   renaming (
--     F₀ to ⟦G⟧;
--     F₁ to ⟦G⟧₁
--   )
--
-- Ext-hom-inv :
--   CPsh.PseudonatTrans (Ext-ob F) (Ext-ob G)
--   → F ⇒ G
-- Ext-hom-inv α = CMor σ π
--   where
--   米→ :
--     (A : HGpd.ob)
--     → (∀ (X : HGpd.ob) → (HGpd.Hom[ A , X ]) → ⟨ ⟦G⟧ X ⟩)
--     → ⟨ ⟦G⟧ A ⟩
--   米→ A nat = nat A (idfun _)
--   goal : ∀ (s : S) → Σ S′ (λ σs → P′ σs → P s)
--   goal s =
--     米→
--       (P s , isGpdP)
--       λ X FP→X → α .fst .N-ob X (s , FP→X)
--   σ = goal » fst
--   π = goal » snd
--
-- open import Cubical.Functions.FunExtEquiv
-- open import Cubical.Data.Sigma
-- open import Cubical.Foundations.Path
-- isIso-Ext-hom : isIso (Ext-hom {F} {G})
-- isIso-Ext-hom .fst = Ext-hom-inv
-- isIso-Ext-hom .snd .fst α =
--   CPsh.PseudonatTrans≡ (WNatTrans≡
--     (funExt₂ λ {
--       X (s , v) →
--         sym (α□ v ≡$ (s , idfun _))
--     })
--     λ {X} {Y} f →
--       funExtSquare λ {
--         (s , v) →
--           let
--             Ps : hGroupoid _
--             Ps = P s , isGpdP
--             F₁v = ⟦F⟧₁ {x = Ps} {y = X} v
--             goal : α□ (v » f) ≡
--               F₁v ◃ α□ f ∙ α□ v ▹ ⟦G⟧₁ f
--             goal =
--                 α□ (v » f)
--               ≡⟨ rUnit _ ⟩
--                 α□ (v » f) ∙ refl
--               ≡⟨ α .snd .N-hom-seq v f ⟩
--                 refl ∙ F₁v ◃ α□ f ∙ α□ v ▹ ⟦G⟧₁ f
--               ≡⟨ sym (lUnit _ ) ⟩
--                 F₁v ◃ α□ f ∙ α□ v ▹ ⟦G⟧₁ f
--               ∎
--           in flipSquare 
--             {a₀₁ = α₀ Y (s , v » f)}
--             (compPathR→PathP∙∙ (
--             sym (α□ (v » f)) ≡$ (s , idfun (P s))
--           ≡⟨ cong (λ p → sym p ≡$ (s , idfun (P s))) goal ⟩
--             sym (F₁v ◃ α□ f ∙ α□ v ▹ ⟦G⟧₁ f)
--               ≡$ (s , idfun (P s))
--           ≡⟨ cong sym (congFunct (λ f → f (s , idfun (P s)))
--               (F₁v ◃ α□ f) (α□ v ▹ ⟦G⟧₁ f)) ⟩
--             sym (
--               (F₁v ◃ α□ f ≡$ (s , idfun (P s)))
--               ∙ (α□ v ▹ ⟦G⟧₁ f ≡$ (s , idfun (P s)))
--             )
--           ≡⟨ symDistr _ _ ⟩
--             sym (α□ v ▹ ⟦G⟧₁ f ≡$ (s , idfun (P s)))
--             ∙ sym (F₁v ◃ α□ f ≡$ (s , idfun (P s)))
--           ∎
--         ))
--       }
--     )
--   where
--   open import Cubical.Foundations.Path
--   open CPsh.IsPseudonat
--   α₀ = α .fst .N-ob
--   α□ = α .fst .N-hom
-- isIso-Ext-hom .snd .snd (CMor σ π) = refl
--
-- open import Cubical.Foundations.Equiv
--
-- Ext-hom-equiv : isEquiv (Ext-hom {F} {G})
-- Ext-hom-equiv = isIsoToIsEquiv isIso-Ext-hom
