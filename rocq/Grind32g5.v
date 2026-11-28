(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64n. *)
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
               Grind32e21 Grind32e22 Grind32e24 Grind32e28 Grind32g4.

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

Lemma CASCADE64n : forall w,
  hsteps (HB [23573; 11928; 163; 73; 48; 5] 139039 1 192723 ((46105, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [139039; 23573; 11928; 163; 73; 48; 5] 192722 1 46104 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 522: sTUP *)
  apply (hsteps_trans _ (HC [23573; 11928; 163; 73; 48; 5] 139039 192722 2 ((46103, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X49.
    replace ((46103, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((46105 - 2, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
    apply (sTUP [23573; 11928; 163; 73; 48; 5] 139039 192723 46105 2 ((1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 523: hGRIND_even 96359 *)
  apply (hsteps_trans _ (HB [23573; 11928; 163; 73; 48; 5] 139038 1 192722 ((2, 2) :: (46103, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X50.
    rewrite NUM64X51.
    apply (hGRIND_even 96359 [23573; 11928; 163; 73; 48; 5] 139038 ((46103, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 524: P TUP2_1 *)
  apply (hsteps_trans _ (HC [139039; 23573; 11928; 163; 73; 48; 5] 192722 1 2 ((46101, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X52.
    rewrite NUM64X53.
    replace ((46101, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((46103 - 2, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
    apply (sTUP2_1 [23573; 11928; 163; 73; 48; 5] 139038 192721 46103 ((1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 525: P TDN *)
  apply (hsteps_trans _ (HB [139039; 23573; 11928; 163; 73; 48; 5] 192722 1 4 ((46101, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [139039; 23573; 11928; 163; 73; 48; 5] 192722 ((46101, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 526: sTUP *)
  apply (hsteps_trans _ (HC [139039; 23573; 11928; 163; 73; 48; 5] 192722 3 2 ((46099, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    replace ((46099, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((46101 - 2, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
    apply (sTUP [139039; 23573; 11928; 163; 73; 48; 5] 192722 4 46101 2 ((1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 527: CLEANG_odd 23048 *)
  rewrite NUM64X54.
  rewrite NUM64X55.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
  apply (CLEANG_odd 23048 [139039; 23573; 11928; 163; 73; 48; 5] 192722 ((1, 1) :: repeat (1, 2) 800172 ++ (63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64o: steps 528-528 of the CASCADE64 chain. *)
