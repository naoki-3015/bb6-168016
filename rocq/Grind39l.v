(* ================================================================= *)
(* Phase 71 (tail): the TOP25 front (TOP71_TO_TOP25). *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind38a Grind38ab Grind38h
               Grind39a Grind39h Grind39j.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

(* ----------------------------------------------------------------- *)
(* TOP71_TO_TOP25: the TOP24 state at (2j, 2) reaches TOP25 at     *)
(* the pair (2 * (j - 224257712449), 2).  The front is the Phase 70   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM70h (224257712446 = 224257712447 - 1, inherited from           *)
(* Grind38a.v), the hGRIND_even 112128856221 step rewrites the goal   *)
(* by NUM70a / NUM70b, and the TUP2_1 step rewrites via NUM70i' /  *)
(* NUM70b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S70h0 / S70g1 / S70g2 / S71a1,     *)
(* never by lia on the 224257M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP71_TO_TOP25 : forall j beta, 224257712450 <= j -> 2 <= beta ->
  hsteps (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 1 224257712447
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861 1 448515424899
            ((2 * (j - 224257712449), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 224257712450; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 224257712449).
  { assert (E : 224257712449 = 224257712450 - 1)
      by (exact S71f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 224257712446 + 2 * (j - 224257712449)).
  { assert (E1 : 224257712449 = S (S (S 224257712446)))
      by (exact S71f2).
    assert (E2 : 224257712450 = S (S (S (S 224257712446))))
      by (exact S71f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538
    224257712446 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70h.
    apply (sTUP [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557538 224257712447 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S70h0 | lia]. }
  apply (hsteps_trans _ (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
    149972557537 1 224257712446 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70a. rewrite NUM70b.
    apply (hGRIND_even 112128856221 [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
           149972557537 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S70g1 | exact S70g2]. }
  apply (hsteps_trans _ (HC [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM70i'. rewrite NUM70b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 149972557537
           224257712445 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 224257712446
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
    0 3 2 (repeat (1, 2) 224257712446
     ++ ((2 * (j - 224257712449), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 224257712446 (2 * (j - 224257712449))
           [149972557538; 26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S71a1 | lia]. }
  apply (CASCADE71 ((2 * (j - 224257712449), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP71_TO_TOP25.
