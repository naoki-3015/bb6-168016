(* ================================================================= *)
(* Phase 71 (tail): the r25 = 6 closing (TOP71_6). *)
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
               Grind39a Grind39ab Grind39h.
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

Lemma TOP71_6 : forall beta, 2 <= beta ->
  hsteps (HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861 1 448515424899
            ((6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [448515424899; 321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
            (beta + 4) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
    321765375861 448515424898 2
    ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71h.
    apply (sTUP [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861 448515424899
           6 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S71h0 | lia]. }
  apply (hsteps_trans _ (HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
    321765375860 1 448515424898 ((2, 2) :: (4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71a. rewrite NUM71b.
    apply (hGRIND_even 224257712447 [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
           321765375860 ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S71g1 | exact S71g2]. }
  apply (hsteps_trans _ (HC [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898 1 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71i'. rewrite NUM71b.
    assert (E : ((4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375860
           448515424897 4 ((1, 1) :: repeat (1, 2) (beta - 1)) 1); lia. }
  apply (hsteps_trans _ (HB [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898 1 4
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898
           ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HB [448515424899; 321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 5 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71e'.
    apply (sTRANS2_1 [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
           448515424898 3 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (beta + 4) with (5 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [448515424899; 321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 5 beta); lia.
Qed.

Print Assumptions TOP71_6.
