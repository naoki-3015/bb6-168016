(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74jf. *)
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
               Grind42e13 Grind42e2 Grind42e216 Grind42e227 Grind42e238 Grind42e24 Grind42e260 Grind42e35 Grind42e46 Grind42e57 Grind42m1 Grind42m2 Grind42m3 Grind42g172.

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

Lemma CASCADE74jf : forall w,
  hsteps (HB [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 365382682191 1 703482542553 ((642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 1 642147448724 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  (* step 7060: sTUP *)
  apply (hsteps_trans _ (HC [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 365382682191 703482542552 2 ((642147448723, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)).
  {
    rewrite NUM74X1011.
    rewrite NUM74X1012.
    apply (sTUP [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 365382682191 703482542553 642147448725 2 ((1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
  }
  (* step 7061: hGRIND_even 351741271274 *)
  apply (hsteps_trans _ (HB [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 365382682190 1 703482542552 ((2, 2) :: (642147448723, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)).
  {
    rewrite NUM74X1013.
    rewrite NUM74X1014.
    apply (hGRIND_even 351741271274 [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 365382682190 ((642147448723, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); [exact P74u7061 | exact P74s7061].
  }
  (* step 7062: P TUP2_1 *)
  apply (hsteps_trans _ (HC [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 1 2 ((642147448721, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)).
  {
    rewrite NUM74X1015.
    rewrite NUM74X1016.
    rewrite NUM74X1017.
    apply (sTUP2_1 [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 365382682190 703482542551 642147448723 ((1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
  }
  (* step 7063: P TDN *)
  apply (hsteps_trans _ (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 1 4 ((642147448721, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)).
  {
    apply (sTDN [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 ((642147448721, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
  }
  (* step 7064: sTUP *)
  apply (hsteps_trans _ (HC [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 3 2 ((642147448719, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)).
  {
    rewrite NUM74X1018.
    apply (sTUP [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 4 642147448721 2 ((1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
  }
  (* step 7065: CLEANG_odd 321073724358 *)
  rewrite NUM74X1019.
  rewrite NUM74X1020.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1808013721808 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) by sec_eq.
  apply (CLEANG_odd 321073724358 [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 703482542552 ((1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact P74s7065.
Qed.

(* CASCADE74jg: steps 7066-7066 of the CASCADE74 chain. *)
